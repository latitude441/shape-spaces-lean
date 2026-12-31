# Verification guide, third part: the other definitions

This file belongs to [VERIFY.md](VERIFY.md), release `shape-spaces-v2.3`.

The definitions of the project that only the statements in `VERIFY-STATEMENTS.md` use, by file. The text is what Lean prints for the compiled definition. `SpecificationAudit.md` compares the main ones with the paper, and for standard notions with the usual definition from general knowledge (no book page was opened), and gives examples on which you can test them.

### File `NamelessShapes/Challenge.lean`

<a id="def-namelessshapes-challenge-isrealsemialgebraic"></a>
**`NamelessShapes.Challenge.IsRealSemialgebraic`** (line 168). Semialgebraic over `ℝ`: a finite union of sets that are given by finitely many equations and strict inequalities with real coefficients.

```lean
def NamelessShapes.Challenge.IsRealSemialgebraic : {ν : Type} → Set (ν → ℝ) → Prop :=
fun {ν : Type} (B : Set (ν → ℝ)) ↦
  ∃ (F : Set (Set (ν → ℝ))),
    F.Finite ∧
      (∀ A ∈ F,
          ∃ (E : Finset (MvPolynomial ν ℝ)) (P : Finset (MvPolynomial ν ℝ)),
            A = {x : ν → ℝ | (∀ f ∈ E, (MvPolynomial.eval x) f = 0) ∧ ∀ f ∈ P, 0 < (MvPolynomial.eval x) f}) ∧
        B = ⋃₀ F
```

### File `Library/AllDims/Base.lean`

<a id="def-pt4-g-pyr"></a>
**`PT4.G.pyr`** (line 78). THE PYRAMID over v: the names V and one more name `none`; the old points in the hyperplane x_last = 0, the apex (0, .., 0, 1).

```lean
def PT4.G.pyr : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Option V → Fin (d + 1) → ℝ :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (x : Option V) ↦
  match (motive := Option V → Fin (d + 1) → ℝ) x with
  | none => Fin.snoc 0 1
  | some i => Fin.snoc (v i) 0
```

### File `Library/BasicSys/Defs.lean`

<a id="def-pt4-ari-ev"></a>
**`PT4.Ari.ev`** (line 31). The value of a polynomial with rational coefficients at a real point.

```lean
def PT4.Ari.ev.{u_1} : {s : Type u_1} → (s → ℝ) → MvPolynomial s ℚ → ℝ :=
fun {s : Type u_1} (y : s → ℝ) (f : MvPolynomial s ℚ) ↦ (MvPolynomial.aeval y) f
```

<a id="def-pt4-ari-basic"></a>
**`PT4.Ari.Basic`** (line 34). The basic set of the equations f = 0, f in E, and the strict inequalities f > 0, f in H.

```lean
def PT4.Ari.Basic.{u_1} : {s : Type u_1} → Finset (MvPolynomial s ℚ) → Finset (MvPolynomial s ℚ) → Set (s → ℝ) :=
fun {s : Type u_1} (E H : Finset (MvPolynomial s ℚ)) ↦
  {y : s → ℝ | (∀ f ∈ E, PT4.Ari.ev y f = 0) ∧ ∀ f ∈ H, 0 < PT4.Ari.ev y f}
```

Uses: [`PT4.Ari.ev`](#def-pt4-ari-ev).

### File `Library/Classes/Exist.lean`

<a id="def-pt4-cls-sys0"></a>
**`PT4.Cls.Sys0`** (line 128). The conditions (I1) to (I3) of `ArithSys`, without the rigidity (I4).

```lean
structure PT4.Cls.Sys0 {ι : Type} (N1 M1 : ℕ) (X : Finset ℝ) (C : ι → PT4.Arith.Ell) : Prop
number of parameters: 5
fields:
  PT4.Cls.Sys0.hX : ∀ x ∈ X, 0 < x ∧ x < ↑N1 ∧ ∀ (k : ℤ), x ≠ ↑k
  PT4.Cls.Sys0.ell : ∀ (i : ι), 0 < (C i).la ∧ 0 < (C i).mu ∧ 0 < (C i).rho
  PT4.Cls.Sys0.I1 : ∀ (i : ι) (x z : ℝ), ↑N1 ≤ x ∨ ↑M1 ≤ z → 0 < (C i).F x z
  PT4.Cls.Sys0.I2hole : ∀ (i : ι), ∃ x ∈ PT4.Arith.Cols N1 X, ∃ z ≤ M1, (C i).F x ↑z < 0
  PT4.Cls.Sys0.I2 : ∀ (i j : ι), i ≠ j → ∀ x ∈ PT4.Arith.Cols N1 X, ∀ z ≤ M1, (C i).F x ↑z < 0 → 0 < (C j).F x ↑z
  PT4.Cls.Sys0.I3 : ∀ (i : ι) (e : Fin 5 → ℝ),
      (∀ x ∈ PT4.Arith.Cols N1 X,
          ∀ z ≤ M1, (C i).F x ↑z = 0 → e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * ↑z + e 4 * ↑z ^ 2 = 0) →
        ∃ (k : ℝ), ∀ (x z : ℝ), e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2 = k * (C i).F x z
constructor:
  PT4.Cls.Sys0.mk {ι : Type} {N1 M1 : ℕ} {X : Finset ℝ} {C : ι → PT4.Arith.Ell}
    (hX : ∀ x ∈ X, 0 < x ∧ x < ↑N1 ∧ ∀ (k : ℤ), x ≠ ↑k) (ell : ∀ (i : ι), 0 < (C i).la ∧ 0 < (C i).mu ∧ 0 < (C i).rho)
    (I1 : ∀ (i : ι) (x z : ℝ), ↑N1 ≤ x ∨ ↑M1 ≤ z → 0 < (C i).F x z)
    (I2hole : ∀ (i : ι), ∃ x ∈ PT4.Arith.Cols N1 X, ∃ z ≤ M1, (C i).F x ↑z < 0)
    (I2 : ∀ (i j : ι), i ≠ j → ∀ x ∈ PT4.Arith.Cols N1 X, ∀ z ≤ M1, (C i).F x ↑z < 0 → 0 < (C j).F x ↑z)
    (I3 :
      ∀ (i : ι) (e : Fin 5 → ℝ),
        (∀ x ∈ PT4.Arith.Cols N1 X,
            ∀ z ≤ M1, (C i).F x ↑z = 0 → e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * ↑z + e 4 * ↑z ^ 2 = 0) →
          ∃ (k : ℝ), ∀ (x z : ℝ), e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2 = k * (C i).F x z) :
    PT4.Cls.Sys0 N1 M1 X C
```

Uses: [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.Arith.Cols`](#def-pt4-arith-cols), [`PT4.Arith.Ell.F`](#def-pt4-arith-ell-f).

### File `Library/Classes/Lattice.lean`

<a id="def-pt4-cls-gvec"></a>
**`PT4.Cls.gvec`** (line 46). The vectors of the sides of A, the sides of B and the caps.

```lean
def PT4.Cls.gvec : {κ : Type} → (n m : ℕ) → (ℕ → ℝ) → (ℕ → ℝ) → (κ → PT4.Arith.Ell) → ZMod n ⊕ ZMod m ⊕ κ → Fin 5 → ℝ :=
fun {κ : Type} (n m : ℕ) (f g : ℕ → ℝ) (E : κ → PT4.Arith.Ell) (x : ZMod n ⊕ ZMod m ⊕ κ) ↦
  match (motive := ZMod n ⊕ ZMod m ⊕ κ → Fin 5 → ℝ) x with
  | Sum.inl t => ![PT4.Arith.side n f t.val 0, PT4.Arith.side n f t.val 1, PT4.Arith.side n f t.val 2, 0, 0]
  | Sum.inr (Sum.inl r) => ![PT4.Arith.side m g r.val 0, 0, 0, PT4.Arith.side m g r.val 1, PT4.Arith.side m g r.val 2]
  | Sum.inr (Sum.inr c) => (E c).vec
```

Uses: [`PT4.Arith.side`](#def-pt4-arith-side), [`PT4.Arith.Ell.vec`](#def-pt4-arith-ell-vec), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

### File `Library/Classes/Model.lean`

<a id="def-pt4-cls-ee"></a>
**`PT4.Cls.EE`** (line 44). All caps of a system.

```lean
def PT4.Cls.EE : {ι : Type} →
  (N1 M1 c : ℕ) →
    Finset ℝ → (ι → PT4.Arith.Ell) → ι ⊕ { d : PT4.Arith.Ix0 // PT4.Arith.Ix0.Ok N1 M1 c d } → PT4.Arith.Ell :=
fun {ι : Type} (N1 M1 c : ℕ) (X : Finset ℝ) (C : ι → PT4.Arith.Ell)
    (x : ι ⊕ { d : PT4.Arith.Ix0 // PT4.Arith.Ix0.Ok N1 M1 c d }) ↦
  match x with
  | Sum.inl i => C i
  | Sum.inr d => PT4.Arith.cap0 N1 M1 X ↑d
```

Uses: [`PT4.Arith.Ix0.Ok`](#def-pt4-arith-ix0-ok), [`PT4.Arith.cap0`](#def-pt4-arith-cap0), [`PT4.Arith.Ix0`](#def-pt4-arith-ix0), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

### File `Library/DimSix/Main.lean`

<a id="def-pu6-ispolytope"></a>
**`PU6.IsPolytope`** (line 60). `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.

```lean
def PU6.IsPolytope : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦ affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v
```

<a id="def-pu6-isface"></a>
**`PU6.IsFace`** (line 64). `Z` is the vertex set of a face of the polytope with vertices `v`: the set where a valid affine inequality is tight.

```lean
def PU6.IsFace : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Set ι → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) ↦
  ∃ (b : ℝ) (a : Fin d → ℝ),
    (∀ (i : ι), 0 ≤ b + ∑ k : Fin d, a k * v i k) ∧ Z = {i : ι | b + ∑ k : Fin d, a k * v i k = 0}
```

<a id="def-pu6-iscombiso"></a>
**`PU6.IsCombIso`** (line 68). The bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions.

```lean
def PU6.IsCombIso : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → ι ≃ κ → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) ↦
  ∀ (Z : Set ι), PU6.IsFace v Z ↔ PU6.IsFace w (⇑σ '' Z)
```

Uses: [`PU6.IsFace`](#def-pu6-isface).

<a id="def-pu6-isprojiso"></a>
**`PU6.IsProjIso`** (line 76). A projective transformation carries each vertex `v i` to the vertex `w (σ i)`: an invertible linear map of `ℝ × ℝ^d` carries the homogenized vertex `(1, v i)` to a positive multiple of the homogenized vertex `(1, w (σ i))`, for each `i`.

```lean
def PU6.IsProjIso : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → ι ≃ κ → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) ↦
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)) (k : ι → ℝ), ∀ (i : ι), 0 < k i ∧ g (1, v i) = k i • (1, w (σ i))
```

<a id="def-pu6-projequiv"></a>
**`PU6.ProjEquiv`** (line 82). Projective equivalence.

```lean
def PU6.ProjEquiv : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) ↦ ∃ (σ : ι ≃ κ), PU6.IsProjIso v w σ
```

Uses: [`PU6.IsProjIso`](#def-pu6-isprojiso).

### File `Library/EveryGroupActionOccurs/Main.lean`

<a id="def-pt4-cor-orb"></a>
**`PT4.Cor.Orb`** (line 52). S/G: the space of the orbits, with the quotient topology.

```lean
@[reducible] def PT4.Cor.Orb : (G : Type) → [inst : Group G] → (S : Type) → [MulAction G S] → Type :=
fun (G : Type) [Group G] (S : Type) [MulAction G S] ↦ Quot fun (y y' : S) ↦ ∃ (g : G), g • y = y'
```

### File `Library/FacetAllDim/Def.lean`

<a id="def-pt4-dim-f5"></a>
**`PT4.Dim.F5`** (line 118). The functions a0 + a1 x + a2 X + a3 z + a4 Z, by their coefficients.

```lean
@[reducible] def PT4.Dim.F5 : Type :=
Fin 5 → ℝ
```

<a id="def-pt4-dim-ff"></a>
**`PT4.Dim.FF`** (line 121). (1.1): the affine functions on ℝ^(4+r), by their coefficients.

```lean
@[reducible] def PT4.Dim.FF : ℕ → Type :=
fun (r : ℕ) ↦ PT4.Dim.F5 × (Fin r → ℝ)
```

Uses: [`PT4.Dim.F5`](#def-pt4-dim-f5).

<a id="def-pt4-dim-one"></a>
**`PT4.Dim.one`** (line 124). The constant function 1.

```lean
def PT4.Dim.one : PT4.Dim.F5 :=
![1, 0, 0, 0, 0]
```

Uses: [`PT4.Dim.F5`](#def-pt4-dim-f5).

<a id="def-pt4-dim-pp"></a>
**`PT4.Dim.pp`** (line 133). p_j = s_j.

```lean
def PT4.Dim.pp : {r : ℕ} → Fin r → PT4.Dim.FF r :=
fun {r : ℕ} (j : Fin r) ↦ (0, Pi.single j 1)
```

Uses: [`PT4.Dim.F5`](#def-pt4-dim-f5), [`PT4.Dim.FF`](#def-pt4-dim-ff).

<a id="def-pt4-dim-qq"></a>
**`PT4.Dim.qq`** (line 136). q_j = 1 - s_j.

```lean
def PT4.Dim.qq : {r : ℕ} → Fin r → PT4.Dim.FF r :=
fun {r : ℕ} (j : Fin r) ↦ (PT4.Dim.one, -Pi.single j 1)
```

Uses: [`PT4.Dim.F5`](#def-pt4-dim-f5), [`PT4.Dim.FF`](#def-pt4-dim-ff), [`PT4.Dim.one`](#def-pt4-dim-one).

<a id="def-pt4-dim-base"></a>
**`PT4.Dim.Base`** (line 141). A base: the side functions v, u of two polygons with n and m vertices, the caps C_T, the forms A t c = T(t,c), and the set OK.

```lean
structure PT4.Dim.Base (n m : ℕ) (κ : Type) : Type
number of parameters: 3
fields:
  PT4.Dim.Base.v : ZMod n → PT4.Dim.F5
  PT4.Dim.Base.u : ZMod m → PT4.Dim.F5
  PT4.Dim.Base.cap : κ → PT4.Dim.F5
  PT4.Dim.Base.A : ZMod n → ZMod m → Module.Dual ℝ PT4.Dim.F5
  PT4.Dim.Base.ok : ZMod n → ZMod m → Prop
constructor:
  PT4.Dim.Base.mk {n m : ℕ} {κ : Type} (v : ZMod n → PT4.Dim.F5) (u : ZMod m → PT4.Dim.F5) (cap : κ → PT4.Dim.F5)
    (A : ZMod n → ZMod m → Module.Dual ℝ PT4.Dim.F5) (ok : ZMod n → ZMod m → Prop) : PT4.Dim.Base n m κ
```

Uses: [`PT4.Dim.F5`](#def-pt4-dim-f5).

<a id="def-pt4-dim-ix"></a>
**`PT4.Dim.Ix`** (line 184). The names of the vectors LL.

```lean
inductive PT4.Dim.Ix : ℕ → ℕ → Type → ℕ → Type → Type
number of parameters: 5
constructors:
PT4.Dim.Ix.v : {n m : ℕ} → {κ : Type} → {r : ℕ} → {Λ : Type} → ZMod n → PT4.Dim.Ix n m κ r Λ
PT4.Dim.Ix.u : {n m : ℕ} → {κ : Type} → {r : ℕ} → {Λ : Type} → ZMod m → PT4.Dim.Ix n m κ r Λ
PT4.Dim.Ix.cap : {n m : ℕ} → {κ : Type} → {r : ℕ} → {Λ : Type} → κ → PT4.Dim.Ix n m κ r Λ
PT4.Dim.Ix.p : {n m : ℕ} → {κ : Type} → {r : ℕ} → {Λ : Type} → Fin r → PT4.Dim.Ix n m κ r Λ
PT4.Dim.Ix.q : {n m : ℕ} → {κ : Type} → {r : ℕ} → {Λ : Type} → Fin r → PT4.Dim.Ix n m κ r Λ
PT4.Dim.Ix.l : {n m : ℕ} → {κ : Type} → {r : ℕ} → {Λ : Type} → Λ → PT4.Dim.Ix n m κ r Λ
```

<a id="def-pt4-dim-base-vec"></a>
**`PT4.Dim.Base.vec`** (line 192). The vectors LL.

```lean
def PT4.Dim.Base.vec : {n m r : ℕ} →
  {κ Λ : Type} → PT4.Dim.Base n m κ → (Λ → PT4.Dim.FF r) → PT4.Dim.Ix n m κ r Λ → PT4.Dim.FF r :=
fun {n m r : ℕ} {κ Λ : Type} (B : PT4.Dim.Base n m κ) (L : Λ → PT4.Dim.FF r) (x : PT4.Dim.Ix n m κ r Λ) ↦
  match x with
  | PT4.Dim.Ix.v i => (B.v i, 0)
  | PT4.Dim.Ix.u i => (B.u i, 0)
  | PT4.Dim.Ix.cap k => (B.cap k, 0)
  | PT4.Dim.Ix.p j => PT4.Dim.pp j
  | PT4.Dim.Ix.q j => PT4.Dim.qq j
  | PT4.Dim.Ix.l i => L i
```

Uses: [`PT4.Dim.Base`](#def-pt4-dim-base), [`PT4.Dim.F5`](#def-pt4-dim-f5), [`PT4.Dim.FF`](#def-pt4-dim-ff), [`PT4.Dim.Ix`](#def-pt4-dim-ix), [`PT4.Dim.qq`](#def-pt4-dim-qq), [`PT4.Dim.pp`](#def-pt4-dim-pp).

### File `Library/FacetEveryDimension/BaseDefs.lean`

<a id="def-pt4-dm-gbase"></a>
**`PT4.Dm.gbase`** (line 81). The base of the columns f, the rows g and the caps E.

```lean
def PT4.Dm.gbase : {κ : Type} →
  (n m : ℕ) → (ℕ → ℝ) → (ℕ → ℝ) → (κ → PT4.Arith.Ell) → (ZMod n → ZMod m → Prop) → PT4.Dim.Base n m κ :=
fun {κ : Type} (n m : ℕ) (f g : ℕ → ℝ) (E : κ → PT4.Arith.Ell) (ok : ZMod n → ZMod m → Prop) ↦
  { v := fun (i : ZMod n) ↦ PT4.Cls.gvec n m f g E (Sum.inl i),
    u := fun (i : ZMod m) ↦ PT4.Cls.gvec n m f g E (Sum.inr (Sum.inl i)), cap := fun (k : κ) ↦ (E k).vec,
    A := fun (t : ZMod n) (c : ZMod m) ↦ PT4.Arith.TL (PT4.Arith.pt (f t.val)) (PT4.Arith.pt (g c.val)), ok := ok }
```

Uses: [`PT4.Cls.gvec`](#def-pt4-cls-gvec), [`PT4.Arith.pt`](#def-pt4-arith-pt), [`PT4.Dim.Base`](#def-pt4-dim-base), [`PT4.Arith.Ell.vec`](#def-pt4-arith-ell-vec), [`PT4.Arith.TL`](#def-pt4-arith-tl), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-dm-pnt"></a>
**`PT4.Dm.pnt`** (line 123). The value at the point (p, q; τ).

```lean
def PT4.Dm.pnt : {r : ℕ} → ℝ × ℝ → ℝ × ℝ → (Fin r → ℝ) → Module.Dual ℝ (PT4.Dim.FF r) :=
fun {r : ℕ} (p q : ℝ × ℝ) (τ : Fin r → ℝ) ↦ LinearMap.coprod (PT4.Arith.TL p q) (∑ j : Fin r, τ j • LinearMap.proj j)
```

Uses: [`PT4.Dim.F5`](#def-pt4-dim-f5), [`PT4.Dim.FF`](#def-pt4-dim-ff), [`PT4.Arith.TL`](#def-pt4-arith-tl).

### File `Library/FacetEveryDimension/CutDefs.lean`

<a id="def-pt4-dm-ct-hz"></a>
**`PT4.Dm.Ct.hz`** (line 45). The cap form of the limit star.

```lean
def PT4.Dm.Ct.hz : (D : ℕ) → PT4.Dm.EV (D + 2) :=
fun (D : ℕ) ↦ Fin.snoc (fun (x : Fin (D + 1)) ↦ 1) (-40)
```

Uses: [`PT4.Dm.EV`](#def-pt4-dm-ev).

### File `Library/FacetEveryDimension/Defs.lean`

<a id="def-pt4-dm-ev"></a>
**`PT4.Dm.EV`** (line 37). The space `ℝ^m` of the lists of `m` real numbers.

```lean
@[reducible] def PT4.Dm.EV : ℕ → Type :=
fun (m : ℕ) ↦ Fin m → ℝ
```

<a id="def-pt4-dm-pol"></a>
**`PT4.Dm.Pol`** (line 40). x lists the extreme rays, h the facet forms of a pointed cone with inner points, each once.

```lean
structure PT4.Dm.Pol {m : ℕ} {ι φ : Type} [Fintype ι] [Fintype φ] (x : ι → PT4.Dm.EV m) (h : φ → PT4.Dm.EV m) : Prop
number of parameters: 7
fields:
  PT4.Dm.Pol.nn : ∀ (f : φ) (i : ι), 0 ≤ h f ⬝ᵥ x i
  PT4.Dm.Pol.pos : ∃ (l : PT4.Dm.EV m), ∀ (i : ι), 0 < l ⬝ᵥ x i
  PT4.Dm.Pol.nz : ∀ (f : φ), ∃ (i : ι), 0 < h f ⬝ᵥ x i
  PT4.Dm.Pol.kv : ∀ (i : ι) (y : Fin m → ℝ), (∀ (f : φ), h f ⬝ᵥ x i = 0 → h f ⬝ᵥ y = 0) → ∃ (c : ℝ), y = c • x i
  PT4.Dm.Pol.kf : ∀ (f : φ) (y : Fin m → ℝ), (∀ (i : ι), h f ⬝ᵥ x i = 0 → y ⬝ᵥ x i = 0) → ∃ (c : ℝ), y = c • h f
  PT4.Dm.Pol.iv : ∀ (i j : ι) (c : ℝ), x j = c • x i → j = i
  PT4.Dm.Pol.jf : ∀ (f g : φ) (c : ℝ), h g = c • h f → g = f
  PT4.Dm.Pol.comp : ∀ (y : Fin m → ℝ),
      (∀ (f : φ), 0 ≤ h f ⬝ᵥ y) → ∃ (c : ι → ℝ), (∀ (i : ι), 0 ≤ c i) ∧ y = ∑ i : ι, c i • x i
constructor:
  PT4.Dm.Pol.mk {m : ℕ} {ι φ : Type} [Fintype ι] [Fintype φ] {x : ι → PT4.Dm.EV m} {h : φ → PT4.Dm.EV m}
    (nn : ∀ (f : φ) (i : ι), 0 ≤ h f ⬝ᵥ x i) (pos : ∃ (l : PT4.Dm.EV m), ∀ (i : ι), 0 < l ⬝ᵥ x i)
    (nz : ∀ (f : φ), ∃ (i : ι), 0 < h f ⬝ᵥ x i)
    (kv : ∀ (i : ι) (y : Fin m → ℝ), (∀ (f : φ), h f ⬝ᵥ x i = 0 → h f ⬝ᵥ y = 0) → ∃ (c : ℝ), y = c • x i)
    (kf : ∀ (f : φ) (y : Fin m → ℝ), (∀ (i : ι), h f ⬝ᵥ x i = 0 → y ⬝ᵥ x i = 0) → ∃ (c : ℝ), y = c • h f)
    (iv : ∀ (i j : ι) (c : ℝ), x j = c • x i → j = i) (jf : ∀ (f g : φ) (c : ℝ), h g = c • h f → g = f)
    (comp :
      ∀ (y : Fin m → ℝ), (∀ (f : φ), 0 ≤ h f ⬝ᵥ y) → ∃ (c : ι → ℝ), (∀ (i : ι), 0 ≤ c i) ∧ y = ∑ i : ι, c i • x i) :
    PT4.Dm.Pol x h
```

Uses: [`PT4.Dm.EV`](#def-pt4-dm-ev).

<a id="def-pt4-dm-star"></a>
**`PT4.Dm.Star`** (line 51). A star: h = 0, p_e >= 0 is the cone over a simple (m-2)-polytope with exactly the facets p_e, and the side h < 0 is open.

```lean
structure PT4.Dm.Star {m : ℕ} {I : Type} [Fintype I] (h : PT4.Dm.EV m) (p : I → PT4.Dm.EV m) : Prop
number of parameters: 5
fields:
  PT4.Dm.Star.pt : ∀ (y : Fin m → ℝ), h ⬝ᵥ y = 0 → (∀ (e : I), p e ⬝ᵥ y = 0) → y = 0
  PT4.Dm.Star.ind : ∀ (y : Fin m → ℝ),
      y ≠ 0 →
        h ⬝ᵥ y = 0 →
          (∀ (e : I), 0 ≤ p e ⬝ᵥ y) →
            ∀ (a : ℝ) (c : I → ℝ),
              (∀ (e : I), p e ⬝ᵥ y ≠ 0 → c e = 0) → a • h + ∑ e : I, c e • p e = 0 → a = 0 ∧ ∀ (e : I), c e = 0
  PT4.Dm.Star.fac : ∀ (e : I), ∃ (y : Fin m → ℝ), h ⬝ᵥ y = 0 ∧ p e ⬝ᵥ y = 0 ∧ ∀ (e' : I), e' ≠ e → 0 < p e' ⬝ᵥ y
  PT4.Dm.Star.up : ∃ (u : Fin m → ℝ), h ⬝ᵥ u < 0 ∧ ∀ (e : I), 0 < p e ⬝ᵥ u
constructor:
  PT4.Dm.Star.mk {m : ℕ} {I : Type} [Fintype I] {h : PT4.Dm.EV m} {p : I → PT4.Dm.EV m}
    (pt : ∀ (y : Fin m → ℝ), h ⬝ᵥ y = 0 → (∀ (e : I), p e ⬝ᵥ y = 0) → y = 0)
    (ind :
      ∀ (y : Fin m → ℝ),
        y ≠ 0 →
          h ⬝ᵥ y = 0 →
            (∀ (e : I), 0 ≤ p e ⬝ᵥ y) →
              ∀ (a : ℝ) (c : I → ℝ),
                (∀ (e : I), p e ⬝ᵥ y ≠ 0 → c e = 0) → a • h + ∑ e : I, c e • p e = 0 → a = 0 ∧ ∀ (e : I), c e = 0)
    (fac : ∀ (e : I), ∃ (y : Fin m → ℝ), h ⬝ᵥ y = 0 ∧ p e ⬝ᵥ y = 0 ∧ ∀ (e' : I), e' ≠ e → 0 < p e' ⬝ᵥ y)
    (up : ∃ (u : Fin m → ℝ), h ⬝ᵥ u < 0 ∧ ∀ (e : I), 0 < p e ⬝ᵥ u) : PT4.Dm.Star h p
```

Uses: [`PT4.Dm.EV`](#def-pt4-dm-ev).

<a id="def-pt4-dm-fct"></a>
**`PT4.Dm.fct`** (line 58). The facet forms of a host: -h, the second facets p, the hidden facets s.

```lean
def PT4.Dm.fct : {m : ℕ} →
  {I S : Type} → PT4.Dm.EV m → (I → PT4.Dm.EV m) → (S → PT4.Dm.EV m) → Option I ⊕ S → PT4.Dm.EV m :=
fun {m : ℕ} {I S : Type} (h : PT4.Dm.EV m) (p : I → PT4.Dm.EV m) (s : S → PT4.Dm.EV m) (x : Option I ⊕ S) ↦
  match x with
  | Sum.inl none => -h
  | Sum.inl (some e) => p e
  | Sum.inr σ => s σ
```

Uses: [`PT4.Dm.EV`](#def-pt4-dm-ev).

<a id="def-pt4-dm-comb"></a>
**`PT4.Dm.Comb`** (line 76). The names: forms N, corners G, edges L, bottom vertices B; a corner lies in D+1 forms, the edge ed v a in the D forms of v without Hv v a; the last form of a corner is in each of its edges.

```lean
structure PT4.Dm.Comb (D : ℕ) (G N L B : Type) : Type
number of parameters: 5
fields:
  PT4.Dm.Comb.Hv : G → Fin (D + 1) → N
  PT4.Dm.Comb.e0 : L → G
  PT4.Dm.Comb.e1 : L → G
  PT4.Dm.Comb.tri : L → Fin D → N
  PT4.Dm.Comb.ed : G → Fin D → L
  PT4.Dm.Comb.q : G → Fin D → Fin D → Fin (D + 1)
  PT4.Dm.Comb.Zn : N → B → Prop
  PT4.Dm.Comb.qt : ∀ (v : G) (a i : Fin D), self.Hv v (self.q v a i) = self.tri (self.ed v a) i
  PT4.Dm.Comb.qi : ∀ (v : G) (a : Fin D), Function.Injective (self.q v a)
  PT4.Dm.Comb.qa : ∀ (v : G) (a i : Fin D), self.q v a i ≠ a.castSucc
  PT4.Dm.Comb.hv : ∀ (v : G), Function.Injective (self.Hv v)
  PT4.Dm.Comb.ends : ∀ (v : G) (a : Fin D), v = self.e0 (self.ed v a) ∨ v = self.e1 (self.ed v a)
  PT4.Dm.Comb.at0 : ∀ (l : L), ∃ (a : Fin D), self.ed (self.e0 l) a = l
  PT4.Dm.Comb.at1 : ∀ (l : L), ∃ (a : Fin D), self.ed (self.e1 l) a = l
  PT4.Dm.Comb.only : ∀ (l : L) (v : G),
      (∀ (i : Fin D), ∃ (m : Fin (D + 1)), self.Hv v m = self.tri l i) → v = self.e0 l ∨ v = self.e1 l
  PT4.Dm.Comb.inj : ∀ (v w : G), (∀ (m : Fin (D + 1)), ∃ (m' : Fin (D + 1)), self.Hv w m' = self.Hv v m) → v = w
  PT4.Dm.Comb.ne : ∀ (l : L), self.e0 l ≠ self.e1 l
  PT4.Dm.Comb.bz : ∀ (l : L) (b : B), ∃ (i : Fin D), ¬self.Zn (self.tri l i) b
  PT4.Dm.Comb.cov : ∀ (n : N), ∃ (v : G) (m : Fin (D + 1)), self.Hv v m = n
  PT4.Dm.Comb.fi : ∀ (b b' : B), (∀ (n : N), self.Zn n b → self.Zn n b') → b' = b
  PT4.Dm.Comb.con : ∀ (v w : G),
      Relation.ReflTransGen (fun (v w : G) ↦ ∃ (l : L), v = self.e0 l ∧ w = self.e1 l ∨ v = self.e1 l ∧ w = self.e0 l) v
        w
constructor:
  PT4.Dm.Comb.mk {D : ℕ} {G N L B : Type} (Hv : G → Fin (D + 1) → N) (e0 e1 : L → G) (tri : L → Fin D → N)
    (ed : G → Fin D → L) (q : G → Fin D → Fin D → Fin (D + 1)) (Zn : N → B → Prop)
    (qt : ∀ (v : G) (a i : Fin D), Hv v (q v a i) = tri (ed v a) i)
    (qi : ∀ (v : G) (a : Fin D), Function.Injective (q v a)) (qa : ∀ (v : G) (a i : Fin D), q v a i ≠ a.castSucc)
    (hv : ∀ (v : G), Function.Injective (Hv v)) (ends : ∀ (v : G) (a : Fin D), v = e0 (ed v a) ∨ v = e1 (ed v a))
    (at0 : ∀ (l : L), ∃ (a : Fin D), ed (e0 l) a = l) (at1 : ∀ (l : L), ∃ (a : Fin D), ed (e1 l) a = l)
    (only : ∀ (l : L) (v : G), (∀ (i : Fin D), ∃ (m : Fin (D + 1)), Hv v m = tri l i) → v = e0 l ∨ v = e1 l)
    (inj : ∀ (v w : G), (∀ (m : Fin (D + 1)), ∃ (m' : Fin (D + 1)), Hv w m' = Hv v m) → v = w)
    (ne : ∀ (l : L), e0 l ≠ e1 l) (bz : ∀ (l : L) (b : B), ∃ (i : Fin D), ¬Zn (tri l i) b)
    (cov : ∀ (n : N), ∃ (v : G) (m : Fin (D + 1)), Hv v m = n)
    (fi : ∀ (b b' : B), (∀ (n : N), Zn n b → Zn n b') → b' = b)
    (con :
      ∀ (v w : G), Relation.ReflTransGen (fun (v w : G) ↦ ∃ (l : L), v = e0 l ∧ w = e1 l ∨ v = e1 l ∧ w = e0 l) v w) :
    PT4.Dm.Comb D G N L B
```

### File `Library/FacetEveryDimension/Open.lean`

<a id="def-pt4-dm-w-ce"></a>
**`PT4.Dm.W.cE`** (line 46). The i-th coordinate function.

```lean
def PT4.Dm.W.cE : (r : ℕ) → Fin 5 → PT4.Dim.FF r :=
fun (r : ℕ) (i : Fin 5) ↦ (Pi.single i 1, 0)
```

Uses: [`PT4.Dim.F5`](#def-pt4-dim-f5), [`PT4.Dim.FF`](#def-pt4-dim-ff).

### File `Library/FacetFamilyDim/Star.lean`

<a id="def-pt4-fdm-lsr"></a>
**`PT4.Fdm.LSR`** (line 56). The forms of the limit star.

```lean
def PT4.Fdm.LSR : {D : ℕ} →
  {μ : Type} →
    (Fin D → Fin D → Fin (D + 1)) →
      (Fin D → Fin 3 ⊕ μ → Fin D → ℝ) → Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ) → PT4.Dm.EV (D + 2) :=
fun {D : ℕ} {μ : Type} (q : Fin D → Fin D → Fin (D + 1)) (τ : Fin D → Fin 3 ⊕ μ → Fin D → ℝ)
    (x : Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) ↦
  match x with
  | Sum.inl m => Pi.single m.castSucc 1
  | Sum.inr (a, r) => ∑ i : Fin D, τ a r i • Pi.single (q a i).castSucc 1 - Pi.single (Fin.last (D + 1)) 1
```

Uses: [`PT4.Dm.EV`](#def-pt4-dm-ev).

### File `Library/FacetFamilyDim/Table.lean`

<a id="def-pt4-fdm-tabr"></a>
**`PT4.Fdm.TabR`** (line 180). What the cuts use of the numbers a^r_s, rows Fin 3 + mu, columns 1..D.

```lean
structure PT4.Fdm.TabR {D : ℕ} {μ : Type} [Fintype μ] (η : ℝ) (α : Fin 3 ⊕ μ → Fin D → ℝ) : Prop
number of parameters: 5
fields:
  PT4.Fdm.TabR.d0 : 0 < η
  PT4.Fdm.TabR.d1 : η ≤ 1 / 1000
  PT4.Fdm.TabR.lo : ∀ (r : Fin 3 ⊕ μ) (s : Fin D), 4 / 5 ≤ α r s
  PT4.Fdm.TabR.four : ∀ (z : Fin D → ℝ) (b : Fin 3 ⊕ μ → ℝ),
      (∀ (s : Fin D), 0 ≤ z s) →
        (∀ (r : Fin 3 ⊕ μ), |b r - 1| ≤ η) →
          (∀ (r : Fin 3 ⊕ μ), b r ≤ ∑ s : Fin D, α r s * z s) →
            ∀ (X : Finset (Fin D)) (Y : Finset (Fin 3 ⊕ μ)),
              (∀ s ∈ X, z s = 0) → (∀ r ∈ Y, ∑ s : Fin D, α r s * z s = b r) → X.card + Y.card ≤ D
  PT4.Fdm.TabR.gp : ∀ (M : Finset (Fin D)) (R : Finset (Fin 3 ⊕ μ)) (c : Fin 3 ⊕ μ → ℝ),
      R.card ≤ M.card → (∀ r ∉ R, c r = 0) → (∀ s ∈ M, ∑ r : Fin 3 ⊕ μ, c r * α r s = 0) → ∀ (r : Fin 3 ⊕ μ), c r = 0
  PT4.Fdm.TabR.fac : ∀ (r : Fin 3 ⊕ μ),
      ∃ (z : Fin D → ℝ),
        (∀ (s : Fin D), 0 < z s) ∧
          ∑ s : Fin D, α r s * z s = 1 ∧ ∀ (r' : Fin 3 ⊕ μ), r' ≠ r → 1 < ∑ s : Fin D, α r' s * z s
  PT4.Fdm.TabR.dt : ∀ (s : Fin D), α (Sum.inl 0) s - 2 * α (Sum.inl 1) s + α (Sum.inl 2) s ≠ 0
constructor:
  PT4.Fdm.TabR.mk {D : ℕ} {μ : Type} [Fintype μ] {η : ℝ} {α : Fin 3 ⊕ μ → Fin D → ℝ} (d0 : 0 < η) (d1 : η ≤ 1 / 1000)
    (lo : ∀ (r : Fin 3 ⊕ μ) (s : Fin D), 4 / 5 ≤ α r s)
    (four :
      ∀ (z : Fin D → ℝ) (b : Fin 3 ⊕ μ → ℝ),
        (∀ (s : Fin D), 0 ≤ z s) →
          (∀ (r : Fin 3 ⊕ μ), |b r - 1| ≤ η) →
            (∀ (r : Fin 3 ⊕ μ), b r ≤ ∑ s : Fin D, α r s * z s) →
              ∀ (X : Finset (Fin D)) (Y : Finset (Fin 3 ⊕ μ)),
                (∀ s ∈ X, z s = 0) → (∀ r ∈ Y, ∑ s : Fin D, α r s * z s = b r) → X.card + Y.card ≤ D)
    (gp :
      ∀ (M : Finset (Fin D)) (R : Finset (Fin 3 ⊕ μ)) (c : Fin 3 ⊕ μ → ℝ),
        R.card ≤ M.card → (∀ r ∉ R, c r = 0) → (∀ s ∈ M, ∑ r : Fin 3 ⊕ μ, c r * α r s = 0) → ∀ (r : Fin 3 ⊕ μ), c r = 0)
    (fac :
      ∀ (r : Fin 3 ⊕ μ),
        ∃ (z : Fin D → ℝ),
          (∀ (s : Fin D), 0 < z s) ∧
            ∑ s : Fin D, α r s * z s = 1 ∧ ∀ (r' : Fin 3 ⊕ μ), r' ≠ r → 1 < ∑ s : Fin D, α r' s * z s)
    (dt : ∀ (s : Fin D), α (Sum.inl 0) s - 2 * α (Sum.inl 1) s + α (Sum.inl 2) s ≠ 0) : PT4.Fdm.TabR η α
```

### File `Library/FacetLists/Reg.lean`

<a id="def-pt4-fp-reg"></a>
**`PT4.Fp.Reg`** (line 37). A regular function on a basic set: one quotient of two polynomials with rational coefficients whose denominator has no zero on the set.

```lean
def PT4.Fp.Reg : {s : Type} → (E H : Finset (MvPolynomial s ℚ)) → (↑(PT4.Ari.Basic E H) → ℝ) → Prop :=
fun {s : Type} (E H : Finset (MvPolynomial s ℚ)) (f : ↑(PT4.Ari.Basic E H) → ℝ) ↦
  ∃ (p : MvPolynomial s ℚ) (q : MvPolynomial s ℚ),
    ∀ (y : ↑(PT4.Ari.Basic E H)), PT4.Ari.ev (↑y) q ≠ 0 ∧ f y = PT4.Ari.ev (↑y) p / PT4.Ari.ev (↑y) q
```

Uses: [`PT4.Ari.Basic`](#def-pt4-ari-basic), [`PT4.Ari.ev`](#def-pt4-ari-ev).

### File `Library/FinitelyManyFacets/Main.lean`

<a id="def-pt4fin-eh"></a>
**`PT4Fin.Eh`** (line 91). The space `ℝ × ℝ^d` of the homogeneous coordinates.

```lean
@[reducible] def PT4Fin.Eh : ℕ → Type :=
fun (d : ℕ) ↦ ℝ × (Fin d → ℝ)
```

<a id="def-pt4fin-isfacet"></a>
**`PT4Fin.IsFacet`** (line 415). `Z` is the vertex set of a facet: a maximal proper face.

```lean
def PT4Fin.IsFacet : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Set ι → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) ↦
  PU6.IsFace v Z ∧ Z ≠ Set.univ ∧ ∀ (Z' : Set ι), PU6.IsFace v Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ
```

Uses: [`PU6.IsFace`](#def-pu6-isface).

<a id="def-pt4fin-hom"></a>
**`PT4Fin.hom`** (line 420). The homogenized vertices.

```lean
@[reducible] def PT4Fin.hom : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → ι → PT4Fin.Eh d :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (i : ι) ↦ (1, v i)
```

Uses: [`PT4Fin.Eh`](#def-pt4fin-eh).

### File `Library/GlueBlocksToChambers/AffineCones.lean`

<a id="def-pt4-mf-chm"></a>
**`PT4.Mf.chM`** (line 51). (t, p) as a vector of R^(m+1).

```lean
def PT4.Mf.chM : (m : ℕ) → PT4Fin.Eh m ≃ₗ[ℝ] PT4.Dm.EV (m + 1) :=
fun (m : ℕ) ↦
  { toFun := fun (p : PT4Fin.Eh m) ↦ Fin.cons p.1 p.2, map_add' := PT4.Mf.chM._proof_1 m,
    map_smul' := PT4.Mf.chM._proof_2 m, invFun := fun (z : PT4.Dm.EV (m + 1)) ↦ (z 0, Fin.tail z),
    left_inv := PT4.Mf.chM._proof_4 m, right_inv := PT4.Mf.chM._proof_5 m }
```

Uses: [`PT4.Dm.EV`](#def-pt4-dm-ev), [`PT4Fin.Eh`](#def-pt4fin-eh).

<a id="def-pt4-mf-hm"></a>
**`PT4.Mf.hm`** (line 60). The vector (1, v i).

```lean
def PT4.Mf.hm : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → V → PT4.Dm.EV (d + 1) :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (i : V) ↦ Fin.cons 1 (v i)
```

Uses: [`PT4.Dm.EV`](#def-pt4-dm-ev).

### File `Library/Group/AbsLift.lean`

<a id="def-pt4-abs-ed"></a>
**`PT4.Abs.Ed`** (line 39). The Euclidean space of dimension d.

```lean
@[reducible] def PT4.Abs.Ed : ℕ → Type :=
fun (d : ℕ) ↦ EuclideanSpace ℝ (Fin d)
```

### File `Library/Group/Aut.lean`

<a id="def-pt4-grp-combaut"></a>
**`PT4.Grp.combAut`** (line 51). All automorphisms of the face lattice, as permutations of the vertices.

```lean
def PT4.Grp.combAut : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Subgroup (Equiv.Perm ι) :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦
  { carrier := {σ : Equiv.Perm ι | PU6.IsCombIso v v σ}, mul_mem' := @PT4.Grp.combAut._proof_1 ι d v,
    one_mem' := PT4.Grp.combAut._proof_2 v, inv_mem' := @PT4.Grp.combAut._proof_3 ι d v }
```

Uses: [`PU6.IsCombIso`](#def-pu6-iscombiso).

### File `Library/GroupWithMarkedFaces/Names.lean`

<a id="def-pt4-gf-av"></a>
**`PT4.Gf.av`** (line 49). The action on the names of the vertices.

```lean
def PT4.Gf.av : {G Q A : Type} → [inst : Group G] → [MulAction G A] → G → A ⊕ G × Q → A ⊕ G × Q :=
fun {G Q A : Type} [Group G] [MulAction G A] (g : G) ↦ Sum.map (fun (x : A) ↦ g • x) (PT4.Syd.sh g)
```

Uses: [`PT4.Syd.sh`](#def-pt4-syd-sh).

### File `Library/LargeLayout/Hosts.lean`

<a id="def-markedfacets-largelayouts-facetforms"></a>
**`MarkedFacets.LargeLayouts.facetForms`** (line 74). The facet forms of a host: the name `inl none` is for `-h`, the name `inl (some i)` for `p i`, the name `inr k` for the further form `q k`.

```lean
def MarkedFacets.LargeLayouts.facetForms : {n : ℕ} →
  {I K : Type} → (Fin n → ℝ) → (I → Fin n → ℝ) → (K → Fin n → ℝ) → Option I ⊕ K → Fin n → ℝ :=
fun {n : ℕ} {I K : Type} (h : Fin n → ℝ) (p : I → Fin n → ℝ) (q : K → Fin n → ℝ) ↦
  Sum.elim (fun (o : Option I) ↦ o.elim (-h) p) q
```

<a id="def-markedfacets-largelayouts-ishostfamily"></a>
**`MarkedFacets.LargeLayouts.IsHostFamily`** (line 78). **(H1), (H2), (H3).** The cones `R y`, `y ∈ S`, with the vertex vectors `x y a` and the facet forms `-h y`, `p y i`, `q y k`, are hosts of the family `(h y; p y)` of stars.

```lean
structure MarkedFacets.LargeLayouts.IsHostFamily {ν I U K : Type} {S : Set (ν → ℝ)} (d : ℕ) (h : ↑S → Fin (d + 1) → ℝ)
  (p : ↑S → I → Fin (d + 1) → ℝ) (x : ↑S → U → Fin (d + 1) → ℝ) (q : ↑S → K → Fin (d + 1) → ℝ)
  (Z : Option I ⊕ K → U → Prop) : Prop
number of parameters: 11
fields:
  MarkedFacets.LargeLayouts.IsHostFamily.cone : ∀ (y : ↑S),
      MarkedFacets.LargeLayouts.IsConeOver d (x y) fun (φ : Option I ⊕ K) ↦
        MarkedFacets.LargeLayouts.form (MarkedFacets.LargeLayouts.facetForms (h y) (p y) (q y) φ)
  MarkedFacets.LargeLayouts.IsHostFamily.table : ∀ (y : ↑S) (φ : Option I ⊕ K) (a : U),
      MarkedFacets.LargeLayouts.facetForms (h y) (p y) (q y) φ ⬝ᵥ x y a = 0 ↔ Z φ a
  MarkedFacets.LargeLayouts.IsHostFamily.regular : ∀ (a : U),
      ∃ (κ : ↑S → ℝ),
        (∀ (y : ↑S), 0 < κ y) ∧
          ∀ (i : Fin (d + 1)), MarkedFacets.LargeLayouts.Notions.IsRegularOn S fun (y : ↑S) ↦ κ y * x y a i
  MarkedFacets.LargeLayouts.IsHostFamily.outside : ∀ (y : ↑S) (k : K) (z : Fin (d + 1) → ℝ),
      h y ⬝ᵥ z = 0 → (∀ (i : I), 0 ≤ p y i ⬝ᵥ z) → 0 ≤ q y k ⬝ᵥ z
  MarkedFacets.LargeLayouts.IsHostFamily.alone : ∀ (a a' : U),
      Z (Sum.inl none) a → (∀ (i : I), Z (Sum.inl (some i)) a → Z (Sum.inl (some i)) a') → a' = a
  MarkedFacets.LargeLayouts.IsHostFamily.lock : ∀ (W : Type) [inst : AddCommGroup W] [inst_1 : _root_.Module ℝ W],
      Module.finrank ℝ W = d + 1 →
        ∀ (w : U → W) (t : K → Module.Dual ℝ W),
          (∀ (k : K) (a : U), 0 ≤ (t k) (w a) ∧ ((t k) (w a) = 0 ↔ Z (Sum.inr k) a)) →
            ∃ (y : ↑S) (Ψ : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] W) (c : U → ℝ), ∀ (a : U), 0 < c a ∧ Ψ (x y a) = c a • w a
constructor:
  MarkedFacets.LargeLayouts.IsHostFamily.mk {ν I U K : Type} {S : Set (ν → ℝ)} {d : ℕ} {h : ↑S → Fin (d + 1) → ℝ}
    {p : ↑S → I → Fin (d + 1) → ℝ} {x : ↑S → U → Fin (d + 1) → ℝ} {q : ↑S → K → Fin (d + 1) → ℝ}
    {Z : Option I ⊕ K → U → Prop}
    (cone :
      ∀ (y : ↑S),
        MarkedFacets.LargeLayouts.IsConeOver d (x y) fun (φ : Option I ⊕ K) ↦
          MarkedFacets.LargeLayouts.form (MarkedFacets.LargeLayouts.facetForms (h y) (p y) (q y) φ))
    (table :
      ∀ (y : ↑S) (φ : Option I ⊕ K) (a : U),
        MarkedFacets.LargeLayouts.facetForms (h y) (p y) (q y) φ ⬝ᵥ x y a = 0 ↔ Z φ a)
    (regular :
      ∀ (a : U),
        ∃ (κ : ↑S → ℝ),
          (∀ (y : ↑S), 0 < κ y) ∧
            ∀ (i : Fin (d + 1)), MarkedFacets.LargeLayouts.Notions.IsRegularOn S fun (y : ↑S) ↦ κ y * x y a i)
    (outside : ∀ (y : ↑S) (k : K) (z : Fin (d + 1) → ℝ), h y ⬝ᵥ z = 0 → (∀ (i : I), 0 ≤ p y i ⬝ᵥ z) → 0 ≤ q y k ⬝ᵥ z)
    (alone : ∀ (a a' : U), Z (Sum.inl none) a → (∀ (i : I), Z (Sum.inl (some i)) a → Z (Sum.inl (some i)) a') → a' = a)
    (lock :
      ∀ (W : Type) [inst : AddCommGroup W] [inst_1 : _root_.Module ℝ W],
        Module.finrank ℝ W = d + 1 →
          ∀ (w : U → W) (t : K → Module.Dual ℝ W),
            (∀ (k : K) (a : U), 0 ≤ (t k) (w a) ∧ ((t k) (w a) = 0 ↔ Z (Sum.inr k) a)) →
              ∃ (y : ↑S) (Ψ : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] W) (c : U → ℝ), ∀ (a : U), 0 < c a ∧ Ψ (x y a) = c a • w a) :
    MarkedFacets.LargeLayouts.IsHostFamily d h p x q Z
```

Uses: [`MarkedFacets.LargeLayouts.Notions.IsRegularOn`](#def-markedfacets-largelayouts-notions-isregularon), [`MarkedFacets.LargeLayouts.IsConeOver`](#def-markedfacets-largelayouts-isconeover), [`MarkedFacets.LargeLayouts.form`](#def-markedfacets-largelayouts-form), [`MarkedFacets.LargeLayouts.facetForms`](#def-markedfacets-largelayouts-facetforms).

<a id="def-markedfacets-largelayouts-containscorner"></a>
**`MarkedFacets.LargeLayouts.ContainsCorner`** (line 99). The facet `φ` contains the sides `a (t - 1)`, `a t`, `b (c - 1)`, `b c`, all `s i` with `i ∉ J` and all `s' i` with `i ∈ J`.

```lean
def MarkedFacets.LargeLayouts.ContainsCorner : {Φ U : Type} →
  {r N f : ℕ} →
    (Φ → U → Prop) →
      (Fin (N + 101 + f) → U) →
        (Fin (N + 101) → U) →
          (Fin r → U) → (Fin r → U) → Φ → Fin (N + 101 + f) → Fin (N + 101) → Finset (Fin r) → Prop :=
fun {Φ U : Type} {r N f : ℕ} (Z : Φ → U → Prop) (a : Fin (N + 101 + f) → U) (b : Fin (N + 101) → U) (s s' : Fin r → U)
    (φ : Φ) (t : Fin (N + 101 + f)) (c : Fin (N + 101)) (J : Finset (Fin r)) ↦
  Z φ (a (t - 1)) ∧ Z φ (a t) ∧ Z φ (b (c - 1)) ∧ Z φ (b c) ∧ (∀ i ∉ J, Z φ (s i)) ∧ ∀ i ∈ J, Z φ (s' i)
```

<a id="def-markedfacets-largelayouts-isvalid"></a>
**`MarkedFacets.LargeLayouts.IsValid`** (line 103). `(t, c, J)` is valid: there is a facet `F(t, c, J)`.

```lean
def MarkedFacets.LargeLayouts.IsValid : {Φ U : Type} →
  {r N f : ℕ} →
    (Φ → U → Prop) →
      (Fin (N + 101 + f) → U) →
        (Fin (N + 101) → U) → (Fin r → U) → (Fin r → U) → Fin (N + 101 + f) → Fin (N + 101) → Finset (Fin r) → Prop :=
fun {Φ U : Type} {r N f : ℕ} (Z : Φ → U → Prop) (a : Fin (N + 101 + f) → U) (b : Fin (N + 101) → U) (s s' : Fin r → U)
    (t : Fin (N + 101 + f)) (c : Fin (N + 101)) (J : Finset (Fin r)) ↦
  ∃ (φ : Φ), MarkedFacets.LargeLayouts.ContainsCorner Z a b s s' φ t c J
```

Uses: [`MarkedFacets.LargeLayouts.ContainsCorner`](#def-markedfacets-largelayouts-containscorner).

<a id="def-markedfacets-largelayouts-isemptycell"></a>
**`MarkedFacets.LargeLayouts.IsEmptyCell`** (line 107). The cell `(t, c)` is empty: `(t, c, J)` is valid for no `J`.

```lean
def MarkedFacets.LargeLayouts.IsEmptyCell : {Φ U : Type} →
  {r N f : ℕ} →
    (Φ → U → Prop) →
      (Fin (N + 101 + f) → U) →
        (Fin (N + 101) → U) → (Fin r → U) → (Fin r → U) → Fin (N + 101 + f) → Fin (N + 101) → Prop :=
fun {Φ U : Type} {r N f : ℕ} (Z : Φ → U → Prop) (a : Fin (N + 101 + f) → U) (b : Fin (N + 101) → U) (s s' : Fin r → U)
    (t : Fin (N + 101 + f)) (c : Fin (N + 101)) ↦
  ∀ (J : Finset (Fin r)), ¬MarkedFacets.LargeLayouts.IsValid Z a b s s' t c J
```

Uses: [`MarkedFacets.LargeLayouts.IsValid`](#def-markedfacets-largelayouts-isvalid).

<a id="def-markedfacets-largelayouts-iscap"></a>
**`MarkedFacets.LargeLayouts.IsCap`** (line 111). A cap: a vertex that is not a side and not a cube vertex.

```lean
def MarkedFacets.LargeLayouts.IsCap : {U : Type} →
  {r N f : ℕ} → (Fin (N + 101 + f) → U) → (Fin (N + 101) → U) → (Fin r → U) → (Fin r → U) → U → Prop :=
fun {U : Type} {r N f : ℕ} (a : Fin (N + 101 + f) → U) (b : Fin (N + 101) → U) (s s' : Fin r → U) (u : U) ↦
  (∀ (t : Fin (N + 101 + f)), u ≠ a t) ∧
    (∀ (c : Fin (N + 101)), u ≠ b c) ∧ (∀ (i : Fin r), u ≠ s i) ∧ ∀ (i : Fin r), u ≠ s' i
```

<a id="def-markedfacets-largelayouts-islargelayout"></a>
**`MarkedFacets.LargeLayouts.IsLargeLayout`** (line 114). **Definition A.1.** The table `Z` of the vertices and facets of a host, of dimension `d = r + 4`, has a large layout with the numbers `(N, k, f)`; the printed `b` is `k` here, and the printed `N_*` is `N`.

```lean
structure MarkedFacets.LargeLayouts.IsLargeLayout {Φ U : Type} {r : ℕ} (own : Φ → Prop) (Z : Φ → U → Prop) (N k f : ℕ)
  (a : Fin (N + 101 + f) → U) (b : Fin (N + 101) → U) (s s' : Fin r → U) : Prop
number of parameters: 12
fields:
  MarkedFacets.LargeLayouts.IsLargeLayout.numbers : 1 ≤ N ∧ 1 ≤ f
  MarkedFacets.LargeLayouts.IsLargeLayout.L1 : Function.Injective (Sum.elim (Sum.elim a b) (Sum.elim s s'))
  MarkedFacets.LargeLayouts.IsLargeLayout.L2 : ∀ (φ : Φ),
      own φ → ∀ (u : U), Z φ u → MarkedFacets.LargeLayouts.IsCap a b s s' u
  MarkedFacets.LargeLayouts.IsLargeLayout.L3a : ∀ (φ : Φ),
      {t : Fin (N + 101 + f) | Z φ (a t)}.ncard ≤ 2 ∧
        ∀ (t t' : Fin (N + 101 + f)), t ≠ t' → Z φ (a t) → Z φ (a t') → t = t' - 1 ∨ t' = t - 1
  MarkedFacets.LargeLayouts.IsLargeLayout.L3b : ∀ (φ : Φ),
      {c : Fin (N + 101) | Z φ (b c)}.ncard ≤ 2 ∧
        ∀ (c c' : Fin (N + 101)), c ≠ c' → Z φ (b c) → Z φ (b c') → c = c' - 1 ∨ c' = c - 1
  MarkedFacets.LargeLayouts.IsLargeLayout.L3s : ∀ (φ : Φ) (i : Fin r), ¬(Z φ (s i) ∧ Z φ (s' i))
  MarkedFacets.LargeLayouts.IsLargeLayout.L3u : ∀ (φ φ' : Φ) (t : Fin (N + 101 + f)) (c : Fin (N + 101))
      (J : Finset (Fin r)),
      MarkedFacets.LargeLayouts.ContainsCorner Z a b s s' φ t c J →
        MarkedFacets.LargeLayouts.ContainsCorner Z a b s s' φ' t c J → φ = φ'
  MarkedFacets.LargeLayouts.IsLargeLayout.L4a : ∀ (t : Fin (N + 101 + f)),
      ↑N / 4 - ↑k ≤
        ↑{c : Fin (N + 101) | ∀ (J : Finset (Fin r)), MarkedFacets.LargeLayouts.IsValid Z a b s s' t c J}.ncard
  MarkedFacets.LargeLayouts.IsLargeLayout.L4b : ∀ (c : Fin (N + 101)),
      ↑N / 4 - ↑k ≤
        ↑{t : Fin (N + 101 + f) | ∀ (J : Finset (Fin r)), MarkedFacets.LargeLayouts.IsValid Z a b s s' t c J}.ncard
  MarkedFacets.LargeLayouts.IsLargeLayout.L5a : ∀ (t : Fin (N + 101 + f)), {φ : Φ | Z φ (a t)}.ncard ≤ 2 ^ (r + 3) * N
  MarkedFacets.LargeLayouts.IsLargeLayout.L5b : ∀ (c : Fin (N + 101)), {φ : Φ | Z φ (b c)}.ncard ≤ 2 ^ (r + 3) * N
  MarkedFacets.LargeLayouts.IsLargeLayout.L5c : ∀ (u : U),
      MarkedFacets.LargeLayouts.IsCap a b s s' u → {φ : Φ | Z φ u}.ncard ≤ k
  MarkedFacets.LargeLayouts.IsLargeLayout.L6a : ∀ (t : Fin (N + 101 + f)),
      (∃ (c : Fin (N + 101)), MarkedFacets.LargeLayouts.IsEmptyCell Z a b s s' t c) ↔ ↑t ≠ 0 ∧ ↑t ≠ N + 101 + f - 1
  MarkedFacets.LargeLayouts.IsLargeLayout.L6b : ∀ (c : Fin (N + 101)),
      (∃ (t : Fin (N + 101 + f)), MarkedFacets.LargeLayouts.IsEmptyCell Z a b s s' t c) ↔ ↑c ≠ 0 ∧ ↑c ≠ N + 101 - 1
  MarkedFacets.LargeLayouts.IsLargeLayout.L6c : ∀ (t : Fin (N + 101 + f)),
      ↑t = N + 101 + f - 100 →
        ↑N / 2 - ↑k ≤ ↑{c : Fin (N + 101) | MarkedFacets.LargeLayouts.IsEmptyCell Z a b s s' t c}.ncard
  MarkedFacets.LargeLayouts.IsLargeLayout.L6d : ∀ (c : Fin (N + 101)),
      ↑c = N + 101 - 100 →
        ↑N / 2 - ↑k ≤ ↑{t : Fin (N + 101 + f) | MarkedFacets.LargeLayouts.IsEmptyCell Z a b s s' t c}.ncard
  MarkedFacets.LargeLayouts.IsLargeLayout.L6e : ∀ (t : Fin (N + 101 + f)),
      ↑t = 99 → {c : Fin (N + 101) | MarkedFacets.LargeLayouts.IsEmptyCell Z a b s s' t c}.ncard ≤ k
  MarkedFacets.LargeLayouts.IsLargeLayout.L6f : ∀ (c : Fin (N + 101)),
      ↑c = 99 → {t : Fin (N + 101 + f) | MarkedFacets.LargeLayouts.IsEmptyCell Z a b s s' t c}.ncard ≤ k
  MarkedFacets.LargeLayouts.IsLargeLayout.L7 : ∀ (i : Fin r),
      ∃ (t : Fin (N + 101 + f)) (c : Fin (N + 101)),
        ∀ (J : Finset (Fin r)), MarkedFacets.LargeLayouts.IsValid Z a b s s' t c J ↔ i ∈ J
  MarkedFacets.LargeLayouts.IsLargeLayout.L8 : ∃ (t : Fin (N + 101 + f)) (c : Fin (N + 101)) (φ : Φ),
      MarkedFacets.LargeLayouts.ContainsCorner Z a b s s' φ t c ∅ ∧
        ∀ (u : U), MarkedFacets.LargeLayouts.IsCap a b s s' u → ¬Z φ u
constructor:
  MarkedFacets.LargeLayouts.IsLargeLayout.mk {Φ U : Type} {r : ℕ} {own : Φ → Prop} {Z : Φ → U → Prop} {N k f : ℕ}
    {a : Fin (N + 101 + f) → U} {b : Fin (N + 101) → U} {s s' : Fin r → U} (numbers : 1 ≤ N ∧ 1 ≤ f)
    (L1 : Function.Injective (Sum.elim (Sum.elim a b) (Sum.elim s s')))
    (L2 : ∀ (φ : Φ), own φ → ∀ (u : U), Z φ u → MarkedFacets.LargeLayouts.IsCap a b s s' u)
    (L3a :
      ∀ (φ : Φ),
        {t : Fin (N + 101 + f) | Z φ (a t)}.ncard ≤ 2 ∧
          ∀ (t t' : Fin (N + 101 + f)), t ≠ t' → Z φ (a t) → Z φ (a t') → t = t' - 1 ∨ t' = t - 1)
    (L3b :
      ∀ (φ : Φ),
        {c : Fin (N + 101) | Z φ (b c)}.ncard ≤ 2 ∧
          ∀ (c c' : Fin (N + 101)), c ≠ c' → Z φ (b c) → Z φ (b c') → c = c' - 1 ∨ c' = c - 1)
    (L3s : ∀ (φ : Φ) (i : Fin r), ¬(Z φ (s i) ∧ Z φ (s' i)))
    (L3u :
      ∀ (φ φ' : Φ) (t : Fin (N + 101 + f)) (c : Fin (N + 101)) (J : Finset (Fin r)),
        MarkedFacets.LargeLayouts.ContainsCorner Z a b s s' φ t c J →
          MarkedFacets.LargeLayouts.ContainsCorner Z a b s s' φ' t c J → φ = φ')
    (L4a :
      ∀ (t : Fin (N + 101 + f)),
        ↑N / 4 - ↑k ≤
          ↑{c : Fin (N + 101) | ∀ (J : Finset (Fin r)), MarkedFacets.LargeLayouts.IsValid Z a b s s' t c J}.ncard)
    (L4b :
      ∀ (c : Fin (N + 101)),
        ↑N / 4 - ↑k ≤
          ↑{t : Fin (N + 101 + f) | ∀ (J : Finset (Fin r)), MarkedFacets.LargeLayouts.IsValid Z a b s s' t c J}.ncard)
    (L5a : ∀ (t : Fin (N + 101 + f)), {φ : Φ | Z φ (a t)}.ncard ≤ 2 ^ (r + 3) * N)
    (L5b : ∀ (c : Fin (N + 101)), {φ : Φ | Z φ (b c)}.ncard ≤ 2 ^ (r + 3) * N)
    (L5c : ∀ (u : U), MarkedFacets.LargeLayouts.IsCap a b s s' u → {φ : Φ | Z φ u}.ncard ≤ k)
    (L6a :
      ∀ (t : Fin (N + 101 + f)),
        (∃ (c : Fin (N + 101)), MarkedFacets.LargeLayouts.IsEmptyCell Z a b s s' t c) ↔ ↑t ≠ 0 ∧ ↑t ≠ N + 101 + f - 1)
    (L6b :
      ∀ (c : Fin (N + 101)),
        (∃ (t : Fin (N + 101 + f)), MarkedFacets.LargeLayouts.IsEmptyCell Z a b s s' t c) ↔ ↑c ≠ 0 ∧ ↑c ≠ N + 101 - 1)
    (L6c :
      ∀ (t : Fin (N + 101 + f)),
        ↑t = N + 101 + f - 100 →
          ↑N / 2 - ↑k ≤ ↑{c : Fin (N + 101) | MarkedFacets.LargeLayouts.IsEmptyCell Z a b s s' t c}.ncard)
    (L6d :
      ∀ (c : Fin (N + 101)),
        ↑c = N + 101 - 100 →
          ↑N / 2 - ↑k ≤ ↑{t : Fin (N + 101 + f) | MarkedFacets.LargeLayouts.IsEmptyCell Z a b s s' t c}.ncard)
    (L6e :
      ∀ (t : Fin (N + 101 + f)),
        ↑t = 99 → {c : Fin (N + 101) | MarkedFacets.LargeLayouts.IsEmptyCell Z a b s s' t c}.ncard ≤ k)
    (L6f :
      ∀ (c : Fin (N + 101)),
        ↑c = 99 → {t : Fin (N + 101 + f) | MarkedFacets.LargeLayouts.IsEmptyCell Z a b s s' t c}.ncard ≤ k)
    (L7 :
      ∀ (i : Fin r),
        ∃ (t : Fin (N + 101 + f)) (c : Fin (N + 101)),
          ∀ (J : Finset (Fin r)), MarkedFacets.LargeLayouts.IsValid Z a b s s' t c J ↔ i ∈ J)
    (L8 :
      ∃ (t : Fin (N + 101 + f)) (c : Fin (N + 101)) (φ : Φ),
        MarkedFacets.LargeLayouts.ContainsCorner Z a b s s' φ t c ∅ ∧
          ∀ (u : U), MarkedFacets.LargeLayouts.IsCap a b s s' u → ¬Z φ u) :
    MarkedFacets.LargeLayouts.IsLargeLayout own Z N k f a b s s'
```

Uses: [`MarkedFacets.LargeLayouts.IsEmptyCell`](#def-markedfacets-largelayouts-isemptycell), [`MarkedFacets.LargeLayouts.IsCap`](#def-markedfacets-largelayouts-iscap), [`MarkedFacets.LargeLayouts.IsValid`](#def-markedfacets-largelayouts-isvalid), [`MarkedFacets.LargeLayouts.ContainsCorner`](#def-markedfacets-largelayouts-containscorner).

<a id="def-markedfacets-largelayouts-isnearfamily"></a>
**`MarkedFacets.LargeLayouts.IsNearFamily`** (line 153). The family `(h y; p y)` of stars over `S` is a regular family whose coefficients differ from those of `(h0; p0)` by less than `ε`.

```lean
def MarkedFacets.LargeLayouts.IsNearFamily : {ν I : Type} →
  {S : Set (ν → ℝ)} →
    (D : ℕ) →
      ℝ → (Fin (D + 2) → ℝ) → (I → Fin (D + 2) → ℝ) → (↑S → Fin (D + 2) → ℝ) → (↑S → I → Fin (D + 2) → ℝ) → Prop :=
fun {ν I : Type} {S : Set (ν → ℝ)} (D : ℕ) (ε : ℝ) (h0 : Fin (D + 2) → ℝ) (p0 : I → Fin (D + 2) → ℝ)
    (h : ↑S → Fin (D + 2) → ℝ) (p : ↑S → I → Fin (D + 2) → ℝ) ↦
  (∀ (y : ↑S),
      MarkedFacets.LargeLayouts.IsStar D (MarkedFacets.LargeLayouts.form (h y)) fun (i : I) ↦
        MarkedFacets.LargeLayouts.form (p y i)) ∧
    (∀ (j : Fin (D + 2)), MarkedFacets.LargeLayouts.Notions.IsRegularOn S fun (y : ↑S) ↦ h y j) ∧
      (∀ (i : I) (j : Fin (D + 2)), MarkedFacets.LargeLayouts.Notions.IsRegularOn S fun (y : ↑S) ↦ p y i j) ∧
        (∀ (y : ↑S) (j : Fin (D + 2)), |h y j - h0 j| < ε) ∧
          ∀ (y : ↑S) (i : I) (j : Fin (D + 2)), |p y i j - p0 i j| < ε
```

Uses: [`MarkedFacets.LargeLayouts.Notions.IsRegularOn`](#def-markedfacets-largelayouts-notions-isregularon), [`MarkedFacets.LargeLayouts.IsStar`](#def-markedfacets-largelayouts-isstar), [`MarkedFacets.LargeLayouts.form`](#def-markedfacets-largelayouts-form).

<a id="def-markedfacets-largelayouts-hashostsofeverylargesize"></a>
**`MarkedFacets.LargeLayouts.HasHostsOfEveryLargeSize`** (line 158). The star `(h0; p0)` in `ℝ^(d+1)`, `d = r + 4`, has **hosts of every large size**.

```lean
def MarkedFacets.LargeLayouts.HasHostsOfEveryLargeSize : (r : ℕ) →
  {I : Type} → (Fin (r + 3 + 2) → ℝ) → (I → Fin (r + 3 + 2) → ℝ) → Prop :=
fun (r : ℕ) {I : Type} (h0 : Fin (r + 3 + 2) → ℝ) (p0 : I → Fin (r + 3 + 2) → ℝ) ↦
  (MarkedFacets.LargeLayouts.IsStar (r + 3) (MarkedFacets.LargeLayouts.form h0) fun (i : I) ↦
      MarkedFacets.LargeLayouts.form (p0 i)) ∧
    ∃ (ε : ℝ),
      0 < ε ∧
        ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)),
          MarkedFacets.LargeLayouts.Notions.IsBasic S →
            S.Nonempty →
              ∀ (h : ↑S → Fin (r + 3 + 2) → ℝ) (p : ↑S → I → Fin (r + 3 + 2) → ℝ),
                MarkedFacets.LargeLayouts.IsNearFamily (r + 3) ε h0 p0 h p →
                  ∃ (f : ℕ) (k : ℕ) (N0 : ℕ),
                    1 ≤ f ∧
                      ∀ (N : ℕ),
                        N0 ≤ N →
                          ∃ (U : Type) (K : Type) (x : Fintype U) (x_1 : Fintype K) (x_2 : ↑S → U → Fin (r + 4 + 1) → ℝ)
                            (q : ↑S → K → Fin (r + 4 + 1) → ℝ) (Z : Option I ⊕ K → U → Prop),
                            MarkedFacets.LargeLayouts.IsHostFamily (r + 4) h p x_2 q Z ∧
                              N < Fintype.card U ∧
                                ∃ (a : Fin (N + 101 + f) → U) (b : Fin (N + 101) → U) (s : Fin r → U) (s' : Fin r → U),
                                  MarkedFacets.LargeLayouts.IsLargeLayout
                                    (fun (φ : Option I ⊕ K) ↦ ∃ (o : Option I), φ = Sum.inl o) Z N k f a b s s'
```

Uses: [`MarkedFacets.LargeLayouts.IsHostFamily`](#def-markedfacets-largelayouts-ishostfamily), [`MarkedFacets.LargeLayouts.IsStar`](#def-markedfacets-largelayouts-isstar), [`MarkedFacets.LargeLayouts.IsLargeLayout`](#def-markedfacets-largelayouts-islargelayout), [`MarkedFacets.LargeLayouts.form`](#def-markedfacets-largelayouts-form), [`MarkedFacets.LargeLayouts.Notions.IsBasic`](#def-markedfacets-largelayouts-notions-isbasic), [`MarkedFacets.LargeLayouts.IsNearFamily`](#def-markedfacets-largelayouts-isnearfamily).

<a id="def-markedfacets-largelayouts-isgood"></a>
**`MarkedFacets.LargeLayouts.IsGood`** (line 165). The star `(h0; p0)` is **good**: near it each regular family of stars is served for every number `N`.

```lean
def MarkedFacets.LargeLayouts.IsGood : (r : ℕ) →
  {I : Type} → (Fin (r + 3 + 2) → ℝ) → (I → Fin (r + 3 + 2) → ℝ) → Prop :=
fun (r : ℕ) {I : Type} (h0 : Fin (r + 3 + 2) → ℝ) (p0 : I → Fin (r + 3 + 2) → ℝ) ↦
  (MarkedFacets.LargeLayouts.IsStar (r + 3) (MarkedFacets.LargeLayouts.form h0) fun (i : I) ↦
      MarkedFacets.LargeLayouts.form (p0 i)) ∧
    ∃ (ε : ℝ),
      0 < ε ∧
        ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)),
          MarkedFacets.LargeLayouts.Notions.IsBasic S →
            S.Nonempty →
              ∀ (h : ↑S → Fin (r + 3 + 2) → ℝ) (p : ↑S → I → Fin (r + 3 + 2) → ℝ),
                MarkedFacets.LargeLayouts.IsNearFamily (r + 3) ε h0 p0 h p →
                  ∀ (N : ℕ),
                    ∃ (U : Type) (K : Type) (x : Fintype U) (x_1 : Fintype K) (x_2 : ↑S → U → Fin (r + 4 + 1) → ℝ) (q :
                      ↑S → K → Fin (r + 4 + 1) → ℝ) (Z : Option I ⊕ K → U → Prop),
                      MarkedFacets.LargeLayouts.IsHostFamily (r + 4) h p x_2 q Z ∧ N ≤ Fintype.card U
```

Uses: [`MarkedFacets.LargeLayouts.IsHostFamily`](#def-markedfacets-largelayouts-ishostfamily), [`MarkedFacets.LargeLayouts.IsStar`](#def-markedfacets-largelayouts-isstar), [`MarkedFacets.LargeLayouts.form`](#def-markedfacets-largelayouts-form), [`MarkedFacets.LargeLayouts.Notions.IsBasic`](#def-markedfacets-largelayouts-notions-isbasic), [`MarkedFacets.LargeLayouts.IsNearFamily`](#def-markedfacets-largelayouts-isnearfamily).

<a id="def-markedfacets-largelayouts-proposition-a-2-ii"></a>
**`MarkedFacets.LargeLayouts.Proposition_A_2_ii`** (line 176). **Proposition A.2 (ii)**, as a statement: each star near a star with hosts of every large size has them, and so has the image under a rational linear bijection `L`, also after the forms `p i` are multiplied by positive rational numbers `β i`.

```lean
def MarkedFacets.LargeLayouts.Proposition_A_2_ii : Prop :=
∀ (r : ℕ) (I : Type) [Fintype I] (h : Fin (r + 3 + 2) → ℝ) (p : I → Fin (r + 3 + 2) → ℝ),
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

Uses: [`MarkedFacets.LargeLayouts.HasHostsOfEveryLargeSize`](#def-markedfacets-largelayouts-hashostsofeverylargesize), [`MarkedFacets.LargeLayouts.IsStar`](#def-markedfacets-largelayouts-isstar), [`MarkedFacets.LargeLayouts.form`](#def-markedfacets-largelayouts-form).

### File `Library/LargeLayout/Notions.lean`

<a id="def-markedfacets-largelayouts-notions-ispolytope"></a>
**`MarkedFacets.LargeLayouts.Notions.IsPolytope`** (line 29). `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely.

```lean
def MarkedFacets.LargeLayouts.Notions.IsPolytope : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦ affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v
```

<a id="def-markedfacets-largelayouts-notions-isface"></a>
**`MarkedFacets.LargeLayouts.Notions.IsFace`** (line 33). `Z` is the set of the vertices of a face: an affine function `b + ∑ a_k y_k` is `≥ 0` at all vertices, and `Z` is the set where it is `0`.

```lean
def MarkedFacets.LargeLayouts.Notions.IsFace : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Set V → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) ↦
  ∃ (b : ℝ) (a : Fin d → ℝ),
    (∀ (i : V), 0 ≤ b + ∑ k : Fin d, a k * v i k) ∧ Z = {i : V | b + ∑ k : Fin d, a k * v i k = 0}
```

<a id="def-markedfacets-largelayouts-notions-isfacet"></a>
**`MarkedFacets.LargeLayouts.Notions.IsFacet`** (line 38). `Z` is the set of the vertices of a facet: a maximal proper face.

```lean
def MarkedFacets.LargeLayouts.Notions.IsFacet : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Set V → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) ↦
  MarkedFacets.LargeLayouts.Notions.IsFace v Z ∧
    Z ≠ Set.univ ∧ ∀ (Z' : Set V), MarkedFacets.LargeLayouts.Notions.IsFace v Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ
```

Uses: [`MarkedFacets.LargeLayouts.Notions.IsFace`](#def-markedfacets-largelayouts-notions-isface).

<a id="def-markedfacets-largelayouts-notions-isbasic"></a>
**`MarkedFacets.LargeLayouts.Notions.IsBasic`** (line 42). `S` is a basic set: the solutions of finitely many equations `f = 0` and finitely many inequalities `f > 0`, where the `f` are polynomials with rational coefficients.

```lean
def MarkedFacets.LargeLayouts.Notions.IsBasic : {ν : Type} → Set (ν → ℝ) → Prop :=
fun {ν : Type} (S : Set (ν → ℝ)) ↦
  ∃ (E : Finset (MvPolynomial ν ℚ)) (P : Finset (MvPolynomial ν ℚ)),
    S = {x : ν → ℝ | (∀ f ∈ E, (MvPolynomial.aeval x) f = 0) ∧ ∀ f ∈ P, 0 < (MvPolynomial.aeval x) f}
```

<a id="def-markedfacets-largelayouts-notions-isregular"></a>
**`MarkedFacets.LargeLayouts.Notions.IsRegular`** (line 47). The function `f` on `X` is regular in the coordinates `co`: it is one quotient of two polynomials with rational coefficients, and the denominator has no zero on `X`.

```lean
def MarkedFacets.LargeLayouts.Notions.IsRegular : {X ν : Type} → (X → ν → ℝ) → (X → ℝ) → Prop :=
fun {X ν : Type} (co : X → ν → ℝ) (f : X → ℝ) ↦
  ∃ (p : MvPolynomial ν ℚ) (q : MvPolynomial ν ℚ),
    ∀ (x : X), (MvPolynomial.aeval (co x)) q ≠ 0 ∧ f x = (MvPolynomial.aeval (co x)) p / (MvPolynomial.aeval (co x)) q
```

<a id="def-markedfacets-largelayouts-notions-isregularon"></a>
**`MarkedFacets.LargeLayouts.Notions.IsRegularOn`** (line 51). A function on a set `S` of points of `ℝ^ν` is regular.

```lean
def MarkedFacets.LargeLayouts.Notions.IsRegularOn : {ν : Type} → (S : Set (ν → ℝ)) → (↑S → ℝ) → Prop :=
fun {ν : Type} (S : Set (ν → ℝ)) (f : ↑S → ℝ) ↦ MarkedFacets.LargeLayouts.Notions.IsRegular Subtype.val f
```

Uses: [`MarkedFacets.LargeLayouts.Notions.IsRegular`](#def-markedfacets-largelayouts-notions-isregular).

### File `Library/LargeLayout/Stars.lean`

<a id="def-markedfacets-largelayouts-form"></a>
**`MarkedFacets.LargeLayouts.form`** (line 49). The form with the coefficients `z`.

```lean
def MarkedFacets.LargeLayouts.form : {n : ℕ} → (Fin n → ℝ) → Module.Dual ℝ (Fin n → ℝ) :=
fun {n : ℕ} (z : Fin n → ℝ) ↦ (dotProductBilin ℝ ℝ) z
```

<a id="def-markedfacets-largelayouts-isconeover"></a>
**`MarkedFacets.LargeLayouts.IsConeOver`** (line 54). The cone generated by the vectors `x a` is the cone over a `D`-polytope `v`, in the hyperplane that is spanned by the vectors: a linear injection takes `(1, v a)` to a positive multiple of `x a`.

```lean
def MarkedFacets.LargeLayouts.IsConeOver : {W V Φ : Type} →
  [inst : AddCommGroup W] → [inst_1 : _root_.Module ℝ W] → ℕ → (V → W) → (Φ → Module.Dual ℝ W) → Prop :=
fun {W V Φ : Type} [AddCommGroup W] [_root_.Module ℝ W] (D : ℕ) (x : V → W) (F : Φ → Module.Dual ℝ W) ↦
  ∃ (v : V → Fin D → ℝ) (T : ℝ × (Fin D → ℝ) →ₗ[ℝ] W),
    MarkedFacets.LargeLayouts.Notions.IsPolytope v ∧
      Function.Injective ⇑T ∧
        (∀ (a : V), ∃ (c : ℝ), 0 < c ∧ T (1, v a) = c • x a) ∧
          (∀ (φ : Φ) (a : V), 0 ≤ (F φ) (x a)) ∧
            (∀ (Z : Set V), MarkedFacets.LargeLayouts.Notions.IsFacet v Z ↔ ∃ (φ : Φ), Z = {a : V | (F φ) (x a) = 0}) ∧
              ∀ (φ φ' : Φ), {a : V | (F φ) (x a) = 0} = {a : V | (F φ') (x a) = 0} → φ = φ'
```

Uses: [`MarkedFacets.LargeLayouts.Notions.IsPolytope`](#def-markedfacets-largelayouts-notions-ispolytope), [`MarkedFacets.LargeLayouts.Notions.IsFacet`](#def-markedfacets-largelayouts-notions-isfacet).

<a id="def-markedfacets-largelayouts-isstar"></a>
**`MarkedFacets.LargeLayouts.IsStar`** (line 60). **Definition 4.1.** `W` is a real vector space of dimension `D + 2`.

```lean
def MarkedFacets.LargeLayouts.IsStar : {W I : Type} →
  [inst : AddCommGroup W] → [inst_1 : _root_.Module ℝ W] → ℕ → Module.Dual ℝ W → (I → Module.Dual ℝ W) → Prop :=
fun {W I : Type} [AddCommGroup W] [_root_.Module ℝ W] (D : ℕ) (h : Module.Dual ℝ W) (p : I → Module.Dual ℝ W) ↦
  Module.finrank ℝ W = D + 2 ∧
    (∃ (V : Type) (x : Fintype V) (x_1 : V → W),
        (∀ (y : W),
            (h y = 0 ∧ ∀ (i : I), 0 ≤ (p i) y) ↔ ∃ (c : V → ℝ), (∀ (a : V), 0 ≤ c a) ∧ y = ∑ a : V, c a • x_1 a) ∧
          MarkedFacets.LargeLayouts.IsConeOver D x_1 p ∧ ∀ (a : V), {i : I | (p i) (x_1 a) = 0}.ncard = D) ∧
      ∃ (u : W), h u < 0 ∧ ∀ (i : I), 0 < (p i) u
```

Uses: [`MarkedFacets.LargeLayouts.IsConeOver`](#def-markedfacets-largelayouts-isconeover).

### File `Library/MarkedFacesJoint/OnePolytope.lean`

<a id="def-pt4-jc-iw"></a>
**`PT4.Jc.iW`** (line 98). The set of the facets that are not marked is finite.

```lean
@[instance_reducible] def PT4.Jc.iW : {Φ : Type} → [Fintype Φ] → {Mk : Set Φ} → Fintype { F : Φ // F ∉ Mk } :=
fun {Φ : Type} [Fintype Φ] {Mk : Set Φ} ↦ Fintype.ofFinite { F : Φ // F ∉ Mk }
```

### File `Library/MarkedFacetSteps/CornerStar.lean`

<a id="def-plm3-simp"></a>
**`PLM3.Simp`** (line 55). T(b) = {z ≥ 0, ⟨a^r, z⟩ ≥ b_r} is simple: at each of its points the linear parts of the tight inequalities are independent.

```lean
def PLM3.Simp : {D : ℕ} → {μ : Type} → [Fintype μ] → (Fin 3 ⊕ μ → Fin D → ℝ) → (Fin 3 ⊕ μ → ℝ) → Prop :=
fun {D : ℕ} {μ : Type} [Fintype μ] (α : Fin 3 ⊕ μ → Fin D → ℝ) (b : Fin 3 ⊕ μ → ℝ) ↦
  ∀ (z : Fin D → ℝ),
    (∀ (s : Fin D), 0 ≤ z s) →
      (∀ (r : Fin 3 ⊕ μ), b r ≤ ∑ s : Fin D, α r s * z s) →
        ∀ (d : Fin D → ℝ) (g : Fin 3 ⊕ μ → ℝ),
          (∀ (s : Fin D), z s ≠ 0 → d s = 0) →
            (∀ (r : Fin 3 ⊕ μ), ∑ s : Fin D, α r s * z s ≠ b r → g r = 0) →
              (∀ (s : Fin D), d s + ∑ r : Fin 3 ⊕ μ, g r * α r s = 0) →
                (∀ (s : Fin D), d s = 0) ∧ ∀ (r : Fin 3 ⊕ μ), g r = 0
```

<a id="def-plm3-tw"></a>
**`PLM3.Tw`** (line 162). What the star at a vertex uses of the vectors of one edge: entries ≥ l, T simple, each a^r gives a facet.

```lean
structure PLM3.Tw {D : ℕ} {μ : Type} [Fintype μ] (l : ℝ) (α : Fin 3 ⊕ μ → Fin D → ℝ) : Prop
number of parameters: 5
fields:
  PLM3.Tw.lo : ∀ (r : Fin 3 ⊕ μ) (s : Fin D), l ≤ α r s
  PLM3.Tw.sm : PLM3.Simp α fun (x : Fin 3 ⊕ μ) ↦ 1
  PLM3.Tw.fac : ∀ (r : Fin 3 ⊕ μ),
      ∃ (z : Fin D → ℝ),
        (∀ (s : Fin D), 0 < z s) ∧
          ∑ s : Fin D, α r s * z s = 1 ∧ ∀ (r' : Fin 3 ⊕ μ), r' ≠ r → 1 < ∑ s : Fin D, α r' s * z s
constructor:
  PLM3.Tw.mk {D : ℕ} {μ : Type} [Fintype μ] {l : ℝ} {α : Fin 3 ⊕ μ → Fin D → ℝ}
    (lo : ∀ (r : Fin 3 ⊕ μ) (s : Fin D), l ≤ α r s) (sm : PLM3.Simp α fun (x : Fin 3 ⊕ μ) ↦ 1)
    (fac :
      ∀ (r : Fin 3 ⊕ μ),
        ∃ (z : Fin D → ℝ),
          (∀ (s : Fin D), 0 < z s) ∧
            ∑ s : Fin D, α r s * z s = 1 ∧ ∀ (r' : Fin 3 ⊕ μ), r' ≠ r → 1 < ∑ s : Fin D, α r' s * z s) :
    PLM3.Tw l α
```

Uses: [`PLM3.Simp`](#def-plm3-simp).

<a id="def-plm3-hw"></a>
**`PLM3.hw`** (line 197). The form Σ z_H - ω.

```lean
def PLM3.hw : (D : ℕ) → ℝ → PT4.Dm.EV (D + 2) :=
fun (D : ℕ) (ω : ℝ) (i : Fin (D + 2)) ↦ Fin.lastCases (-ω) (fun (x : Fin (D + 1)) ↦ 1) i
```

Uses: [`PT4.Dm.EV`](#def-pt4-dm-ev).

### File `Library/MarkedFacetSteps/StarFrame.lean`

<a id="def-plm3-cornerok"></a>
**`PLM3.CornerOK`** (line 130). (A) and (B) of st:corner for the vectors a^r, r in Fin 3 + μ (the first three are a^1, a^2, a^3): positive entries; T = {z ≥ 0, ⟨a^r,z⟩ ≥ 1} is simple, that is, at each of its points the linear parts of the tight inequalities are linearly independent; for each of the D + R inequalities some point of T has only this one tight, so it gives a facet; and (B).

```lean
structure PLM3.CornerOK {D : ℕ} {μ : Type} [Fintype μ] (α : Fin 3 ⊕ μ → Fin D → ℝ) : Prop
number of parameters: 4
fields:
  PLM3.CornerOK.pos : ∀ (r : Fin 3 ⊕ μ) (s : Fin D), 0 < α r s
  PLM3.CornerOK.simple : ∀ (z : Fin D → ℝ),
      (∀ (s : Fin D), 0 ≤ z s) →
        (∀ (r : Fin 3 ⊕ μ), 1 ≤ ∑ s : Fin D, α r s * z s) →
          ∀ (d : Fin D → ℝ) (g : Fin 3 ⊕ μ → ℝ),
            (∀ (s : Fin D), z s ≠ 0 → d s = 0) →
              (∀ (r : Fin 3 ⊕ μ), ∑ s : Fin D, α r s * z s ≠ 1 → g r = 0) →
                (∀ (s : Fin D), d s + ∑ r : Fin 3 ⊕ μ, g r * α r s = 0) →
                  (∀ (s : Fin D), d s = 0) ∧ ∀ (r : Fin 3 ⊕ μ), g r = 0
  PLM3.CornerOK.fz : ∀ (s : Fin D),
      ∃ (z : Fin D → ℝ), z s = 0 ∧ (∀ (s' : Fin D), s' ≠ s → 0 < z s') ∧ ∀ (r : Fin 3 ⊕ μ), 1 < ∑ s : Fin D, α r s * z s
  PLM3.CornerOK.fa : ∀ (r : Fin 3 ⊕ μ),
      ∃ (z : Fin D → ℝ),
        (∀ (s : Fin D), 0 < z s) ∧
          ∑ s : Fin D, α r s * z s = 1 ∧ ∀ (r' : Fin 3 ⊕ μ), r' ≠ r → 1 < ∑ s : Fin D, α r' s * z s
  PLM3.CornerOK.B : ∀ (s : Fin D), α (Sum.inl 0) s - 2 * α (Sum.inl 1) s + α (Sum.inl 2) s ≠ 0
constructor:
  PLM3.CornerOK.mk {D : ℕ} {μ : Type} [Fintype μ] {α : Fin 3 ⊕ μ → Fin D → ℝ}
    (pos : ∀ (r : Fin 3 ⊕ μ) (s : Fin D), 0 < α r s)
    (simple :
      ∀ (z : Fin D → ℝ),
        (∀ (s : Fin D), 0 ≤ z s) →
          (∀ (r : Fin 3 ⊕ μ), 1 ≤ ∑ s : Fin D, α r s * z s) →
            ∀ (d : Fin D → ℝ) (g : Fin 3 ⊕ μ → ℝ),
              (∀ (s : Fin D), z s ≠ 0 → d s = 0) →
                (∀ (r : Fin 3 ⊕ μ), ∑ s : Fin D, α r s * z s ≠ 1 → g r = 0) →
                  (∀ (s : Fin D), d s + ∑ r : Fin 3 ⊕ μ, g r * α r s = 0) →
                    (∀ (s : Fin D), d s = 0) ∧ ∀ (r : Fin 3 ⊕ μ), g r = 0)
    (fz :
      ∀ (s : Fin D),
        ∃ (z : Fin D → ℝ),
          z s = 0 ∧ (∀ (s' : Fin D), s' ≠ s → 0 < z s') ∧ ∀ (r : Fin 3 ⊕ μ), 1 < ∑ s : Fin D, α r s * z s)
    (fa :
      ∀ (r : Fin 3 ⊕ μ),
        ∃ (z : Fin D → ℝ),
          (∀ (s : Fin D), 0 < z s) ∧
            ∑ s : Fin D, α r s * z s = 1 ∧ ∀ (r' : Fin 3 ⊕ μ), r' ≠ r → 1 < ∑ s : Fin D, α r' s * z s)
    (B : ∀ (s : Fin D), α (Sum.inl 0) s - 2 * α (Sum.inl 1) s + α (Sum.inl 2) s ≠ 0) : PLM3.CornerOK α
```

### File `Library/MirrorEverySpace/Definitions.lean`

<a id="def-pt4-syd-pe"></a>
**`PT4.Syd.pE`** (line 46). The point of EuclideanSpace with the coordinates x.

```lean
@[reducible] def PT4.Syd.pE : {d : ℕ} → (Fin d → ℝ) → PT4.Abs.Ed d :=
fun {d : ℕ} (x : Fin d → ℝ) ↦ WithLp.toLp 2 x
```

Uses: [`PT4.Abs.Ed`](#def-pt4-abs-ed).

<a id="def-pt4-syd-ismirror"></a>
**`PT4.Syd.IsMirror`** (line 49). The orthogonal reflection in a hyperplane through 0.

```lean
def PT4.Syd.IsMirror : {d : ℕ} → (PT4.Abs.Ed d ≃ₗᵢ[ℝ] PT4.Abs.Ed d) → Prop :=
fun {d : ℕ} (r : PT4.Abs.Ed d ≃ₗᵢ[ℝ] PT4.Abs.Ed d) ↦ ∃ (v : PT4.Abs.Ed d), v ≠ 0 ∧ r = (ℝ ∙ v)ᗮ.reflection
```

Uses: [`PT4.Abs.Ed`](#def-pt4-abs-ed).

### File `Library/NamelessSpaces/ClassHomeo.lean`

<a id="def-pl-n2-sg"></a>
**`PL.N2.sg`** (line 145). `s(g)`: `h(gv, a) = (hgv, a)`, and the action on the vertices of `X_y` outside `V₀`.

```lean
def PL.N2.sg : {m n : ℕ} →
  {G V : Type} →
    [inst : Group G] →
      [inst_1 : MulAction G V] →
        [inst_2 : Fintype V] →
          {S : Set (Fin n → ℝ)} →
            [inst_3 : MulAction G ↑S] →
              {X : ↑S → V → Fin (m + 1) → ℝ} →
                {V0 : Set V} →
                  {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)} →
                    {D : PL.N2.CutData G X V0} →
                      {ω N : ℕ} → PL.N2.Carrier ρ X V0 → (H : PL.N2.HostSys ρ D ω N) → G → Equiv.Perm (PL.N2.Nm H) :=
fun {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G ↑S]
    {X : ↑S → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
    {D : PL.N2.CutData G X V0} {ω N : ℕ} (C : PL.N2.Carrier ρ X V0) (H : PL.N2.HostSys ρ D ω N) (g : G) ↦
  {
    toFun := fun (i : PL.N2.Nm H) ↦
      match i with
      | Sum.inl a => Sum.inl ⟨g • ↑a, PL.N2.sg._proof_1 C g a⟩
      | Sum.inr q => Sum.inr (g * q.1, q.2),
    invFun := fun (i : PL.N2.Nm H) ↦
      match i with
      | Sum.inl a => Sum.inl ⟨g⁻¹ • ↑a, PL.N2.sg._proof_2 C g a⟩
      | Sum.inr q => Sum.inr (g⁻¹ * q.1, q.2),
    left_inv := PL.N2.sg._proof_3 C H g, right_inv := PL.N2.sg._proof_4 C H g }
```

Uses: [`PL.N2.HostSys`](#def-pl-n2-hostsys), [`PL.N2.fm`](#def-pl-n2-fm), [`PL.N2.CutData`](#def-pl-n2-cutdata), [`PL.N2.Hosts`](#def-pl-n2-hosts), [`PL.N2.Nm`](#def-pl-n2-nm), [`PL.N2.IN`](#def-pl-n2-in), [`PL.N2.Carrier`](#def-pl-n2-carrier), [`PL.N2.hv`](#def-pl-n2-hv), [`PL.N2.FN`](#def-pl-n2-fn).

### File `Library/NamelessSpaces/CutEdges.lean`

<a id="def-pl-n2-ct"></a>
**`PL.N2.Ct`** (line 43). A cut along the edge.

```lean
def PL.N2.Ct : {E ι : Type} →
  [inst : AddCommGroup E] →
    [inst_1 : _root_.Module ℝ E] →
      [Fintype ι] →
        Set ι → (ι → Module.Dual ℝ E) → Module.Dual ℝ E → Module.Dual ℝ E → (ι → ℝ) → ℝ → ℝ → Module.Dual ℝ E :=
fun {E ι : Type} [AddCommGroup E] [_root_.Module ℝ E] [Fintype ι] (W : Set ι) (h : ι → Module.Dual ℝ E)
    (one τ : Module.Dual ℝ E) (a : ι → ℝ) (ε κη : ℝ) ↦
  (∑ i : ι, if i ∈ W then a i • h i else 0) - ε • (one + κη • τ)
```

<a id="def-pl-n2-isrefl"></a>
**`PL.N2.IsRefl`** (line 157). The orthogonal matrix `M` is a reflection: the orthogonal reflection in the hyperplane `n^⊥`.

```lean
def PL.N2.IsRefl : {d : ℕ} → Matrix (Fin d) (Fin d) ℝ → Prop :=
fun {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) ↦
  ∃ (u : Fin d → ℝ), u ≠ 0 ∧ ∀ (x : Fin d → ℝ), M.mulVec x = x - (2 * u ⬝ᵥ x / u ⬝ᵥ u) • u
```

<a id="def-pl-n2-eg"></a>
**`PL.N2.Eg`** (line 160). `{v, w}` is an edge of the graph `Γ₀`: an edge of `X_y` with both ends in `V₀`.

```lean
def PL.N2.Eg : {m n : ℕ} → {V : Type} → {S : Set (Fin n → ℝ)} → (↑S → V → Fin (m + 1) → ℝ) → Set V → V → V → Prop :=
fun {m n : ℕ} {V : Type} {S : Set (Fin n → ℝ)} (X : ↑S → V → Fin (m + 1) → ℝ) (V0 : Set V) (v w : V) ↦
  v ∈ V0 ∧ w ∈ V0 ∧ v ≠ w ∧ ∀ (y : ↑S), PU6.IsFace (X y) {v, w}
```

Uses: [`PU6.IsFace`](#def-pu6-isface).

<a id="def-pl-n2-fc"></a>
**`PL.N2.Fc`** (line 163). `Z` is the set of names of a facet of `X_y`.

```lean
def PL.N2.Fc : {m n : ℕ} → {V : Type} → {S : Set (Fin n → ℝ)} → (↑S → V → Fin (m + 1) → ℝ) → Set V → Prop :=
fun {m n : ℕ} {V : Type} {S : Set (Fin n → ℝ)} (X : ↑S → V → Fin (m + 1) → ℝ) (Z : Set V) ↦
  ∀ (y : ↑S), PT4Fin.IsFacet (X y) Z
```

Uses: [`PT4Fin.IsFacet`](#def-pt4fin-isfacet).

<a id="def-pl-n2-carrier"></a>
**`PL.N2.Carrier`** (line 166). A `G`-CARRIER (Section "Carriers with a group", (eq:equi), (P1)-(P3), (G1)-(G4)).

```lean
structure PL.N2.Carrier {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)}
  [MulAction G ↑S] (ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)) (X : ↑S → V → Fin (m + 1) → ℝ) (V0 : Set V) :
  Prop
number of parameters: 12
fields:
  PL.N2.Carrier.poly : ∀ (y : ↑S), PU6.IsPolytope (X y)
  PL.N2.Carrier.reg : ∀ (a : V) (k : Fin (m + 1)), PT4.G.Reg Subtype.val fun (y : { x : Fin n → ℝ // x ∈ S }) ↦ X y a k
  PL.N2.Carrier.lat : ∀ (y y' : ↑S), PU6.IsCombIso (X y) (X y') (Equiv.refl V)
  PL.N2.Carrier.equi : ∀ (g : G) (y : ↑S) (a : V), X (g • y) (g • a) = (↑(ρ g)).mulVec (X y a)
  PL.N2.Carrier.inv0 : ∀ (g : G), ∀ a ∈ V0, g • a ∈ V0
  PL.N2.Carrier.P1 : ∀ v ∈ V0, ∀ (y : ↑S), Nat.card { Z : Set V // PT4Fin.IsFacet (X y) Z ∧ v ∈ Z } = m + 1
  PL.N2.Carrier.P2 : ∀ v ∈ V0, ∀ w ∈ V0, Relation.ReflTransGen (PL.N2.Eg X V0) v w
  PL.N2.Carrier.P3 : ∀ a ∉ V0,
      ∀ (y : ↑S),
        Module.finrank ℝ
            ↥(Submodule.span ℝ
                {φ : Module.Dual ℝ (PT4Fin.Eh (m + 1)) |
                  ∃ (Z : Set V), PT4Fin.IsFacet (X y) Z ∧ a ∈ Z ∧ (∃ v ∈ V0, v ∈ Z) ∧ φ = PL.N2.HF (X y) Z}) =
          m + 1
  PL.N2.Carrier.G1 : ∀ v ∈ V0, ∀ (g : G), g • v = v → g = 1
  PL.N2.Carrier.G2 : ∀ (v w w' : V),
      PL.N2.Eg X V0 v w → PL.N2.Eg X V0 v w' → w ≠ w' → ∀ (g : G), s(g • v, g • w) ≠ s(v, w')
  PL.N2.Carrier.G3 : ∀ (g : G),
      g ≠ 1 →
        ∀ (v w : V),
          PL.N2.Eg X V0 v w →
            s(g • v, g • w) = s(v, w) →
              PL.N2.IsRefl ↑(ρ g) ∧ ∀ (Z : Set V), PL.N2.Fc X Z → v ∈ Z → w ∈ Z → (fun (x : V) ↦ g • x) '' Z = Z
  PL.N2.Carrier.G4 : ∃ (v : V) (w : V), PL.N2.Eg X V0 v w ∧ ∀ (g : G), s(g • v, g • w) = s(v, w) → g = 1
constructor:
  PL.N2.Carrier.mk {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G ↑S]
    {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)} {X : ↑S → V → Fin (m + 1) → ℝ} {V0 : Set V}
    (poly : ∀ (y : ↑S), PU6.IsPolytope (X y))
    (reg : ∀ (a : V) (k : Fin (m + 1)), PT4.G.Reg Subtype.val fun (y : { x : Fin n → ℝ // x ∈ S }) ↦ X y a k)
    (lat : ∀ (y y' : ↑S), PU6.IsCombIso (X y) (X y') (Equiv.refl V))
    (equi : ∀ (g : G) (y : ↑S) (a : V), X (g • y) (g • a) = (↑(ρ g)).mulVec (X y a))
    (inv0 : ∀ (g : G), ∀ a ∈ V0, g • a ∈ V0)
    (P1 : ∀ v ∈ V0, ∀ (y : ↑S), Nat.card { Z : Set V // PT4Fin.IsFacet (X y) Z ∧ v ∈ Z } = m + 1)
    (P2 : ∀ v ∈ V0, ∀ w ∈ V0, Relation.ReflTransGen (PL.N2.Eg X V0) v w)
    (P3 :
      ∀ a ∉ V0,
        ∀ (y : ↑S),
          Module.finrank ℝ
              ↥(Submodule.span ℝ
                  {φ : Module.Dual ℝ (PT4Fin.Eh (m + 1)) |
                    ∃ (Z : Set V), PT4Fin.IsFacet (X y) Z ∧ a ∈ Z ∧ (∃ v ∈ V0, v ∈ Z) ∧ φ = PL.N2.HF (X y) Z}) =
            m + 1)
    (G1 : ∀ v ∈ V0, ∀ (g : G), g • v = v → g = 1)
    (G2 : ∀ (v w w' : V), PL.N2.Eg X V0 v w → PL.N2.Eg X V0 v w' → w ≠ w' → ∀ (g : G), s(g • v, g • w) ≠ s(v, w'))
    (G3 :
      ∀ (g : G),
        g ≠ 1 →
          ∀ (v w : V),
            PL.N2.Eg X V0 v w →
              s(g • v, g • w) = s(v, w) →
                PL.N2.IsRefl ↑(ρ g) ∧ ∀ (Z : Set V), PL.N2.Fc X Z → v ∈ Z → w ∈ Z → (fun (x : V) ↦ g • x) '' Z = Z)
    (G4 : ∃ (v : V) (w : V), PL.N2.Eg X V0 v w ∧ ∀ (g : G), s(g • v, g • w) = s(v, w) → g = 1) : PL.N2.Carrier ρ X V0
```

Uses: [`PT4Fin.IsFacet`](#def-pt4fin-isfacet), [`PL.N2.Fc`](#def-pl-n2-fc), [`PL.N2.HF`](#def-pl-n2-hf), [`PL.N2.IsRefl`](#def-pl-n2-isrefl), [`PL.N2.Eg`](#def-pl-n2-eg), [`PU6.IsCombIso`](#def-pu6-iscombiso), [`PT4Fin.Eh`](#def-pt4fin-eh), [`PT4.G.Reg`](#def-pt4-g-reg), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-pl-n2-nofix"></a>
**`PL.N2.NoFix`** (line 181). The hypothesis on the reflections: no reflection in `G` fixes a point of `S`.

```lean
def PL.N2.NoFix : {m n : ℕ} →
  {G : Type} →
    [inst : Group G] →
      (G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)) → (S : Set (Fin n → ℝ)) → [MulAction G ↑S] → Prop :=
fun {m n : ℕ} {G : Type} [Group G] (ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)) (S : Set (Fin n → ℝ))
    [MulAction G ↑S] ↦
  ∀ (g : G), PL.N2.IsRefl ↑(ρ g) → ∀ (y : ↑S), g • y ≠ y
```

Uses: [`PL.N2.IsRefl`](#def-pl-n2-isrefl).

<a id="def-pl-n2-nsq"></a>
**`PL.N2.nsq`** (line 184). `|y|²`.

```lean
def PL.N2.nsq : {n : ℕ} → (Fin n → ℝ) → ℝ :=
fun {n : ℕ} (y : Fin n → ℝ) ↦ ∑ i : Fin n, y i ^ 2
```

<a id="def-pl-n2-bb"></a>
**`PL.N2.bb`** (line 190). `b(y) = (y, 1)/(1 + |y|²)`; the index `none` is the last one.

```lean
def PL.N2.bb : {n : ℕ} → (Fin n → ℝ) → Option (Fin n) → ℝ :=
fun {n : ℕ} (y : Fin n → ℝ) (x : Option (Fin n)) ↦
  match x with
  | some i => y i / (1 + PL.N2.nsq y)
  | none => 1 / (1 + PL.N2.nsq y)
```

Uses: [`PL.N2.nsq`](#def-pl-n2-nsq).

<a id="def-pl-n2-fi"></a>
**`PL.N2.FI`** (line 195). The names of the slopes of a free edge: `0, 1/4, 1/2; (6 + b_i)/8`.

```lean
inductive PL.N2.FI : ℕ → Type
number of parameters: 1
constructors:
PL.N2.FI.c0 : {n : ℕ} → PL.N2.FI n
PL.N2.FI.c1 : {n : ℕ} → PL.N2.FI n
PL.N2.FI.c2 : {n : ℕ} → PL.N2.FI n
PL.N2.FI.co : {n : ℕ} → Option (Fin n) → PL.N2.FI n
```

<a id="def-pl-n2-mi"></a>
**`PL.N2.MI`** (line 200). The names of the slopes of a mirror edge: `0; o_i/2, o_i, o_i³; o_i e_j`.

```lean
inductive PL.N2.MI : ℕ → Type
number of parameters: 1
constructors:
PL.N2.MI.zero : {n : ℕ} → PL.N2.MI n
PL.N2.MI.half : {n : ℕ} → Fin n → PL.N2.MI n
PL.N2.MI.one : {n : ℕ} → Fin n → PL.N2.MI n
PL.N2.MI.cube : {n : ℕ} → Fin n → PL.N2.MI n
PL.N2.MI.mix : {n : ℕ} → Fin n → Option (Fin n) → PL.N2.MI n
```

<a id="def-pl-n2-idx"></a>
**`PL.N2.Idx`** (line 206). The names of the slopes; `t = none`: a free edge, `t = some s`: a mirror edge with the reflection `s`.

```lean
def PL.N2.Idx : {G : Type} → ℕ → Option G → Type :=
fun {G : Type} (n : ℕ) (x : Option G) ↦
  match x with
  | none => PL.N2.FI n
  | some val => PL.N2.MI n
```

Uses: [`PL.N2.MI`](#def-pl-n2-mi), [`PL.N2.FI`](#def-pl-n2-fi).

<a id="def-pl-n2-oo"></a>
**`PL.N2.oo`** (line 211). `o_i = (b_i - b_i ∘ s)/2` and `e_i = (b_i + b_i ∘ s)/2`.

```lean
def PL.N2.oo : {n : ℕ} →
  {G : Type} → [inst : Group G] → {S : Set (Fin n → ℝ)} → [MulAction G ↑S] → G → Option (Fin n) → ↑S → ℝ :=
fun {n : ℕ} {G : Type} [Group G] {S : Set (Fin n → ℝ)} [MulAction G ↑S] (s : G) (i : Option (Fin n)) (y : ↑S) ↦
  (PL.N2.bb (↑y) i - PL.N2.bb (↑(s • y)) i) / 2
```

Uses: [`PL.N2.bb`](#def-pl-n2-bb).

<a id="def-pl-n2-ee"></a>
**`PL.N2.ee`** (line 214). The even part `(b_i + b_i ∘ s)/2` of the function `b_i` under the action of `s`.

```lean
def PL.N2.ee : {n : ℕ} →
  {G : Type} → [inst : Group G] → {S : Set (Fin n → ℝ)} → [MulAction G ↑S] → G → Option (Fin n) → ↑S → ℝ :=
fun {n : ℕ} {G : Type} [Group G] {S : Set (Fin n → ℝ)} [MulAction G ↑S] (s : G) (i : Option (Fin n)) (y : ↑S) ↦
  (PL.N2.bb (↑y) i + PL.N2.bb (↑(s • y)) i) / 2
```

Uses: [`PL.N2.bb`](#def-pl-n2-bb).

<a id="def-pl-n2-slo"></a>
**`PL.N2.slo`** (line 216). The slopes, (eq:slopes).

```lean
def PL.N2.slo : {n : ℕ} →
  {G : Type} → [inst : Group G] → {S : Set (Fin n → ℝ)} → [MulAction G ↑S] → (t : Option G) → PL.N2.Idx n t → ↑S → ℝ :=
fun {n : ℕ} {G : Type} [Group G] {S : Set (Fin n → ℝ)} [MulAction G ↑S] (x : Option G) (x_1 : PL.N2.Idx n x)
    (x_2 : ↑S) ↦
  match x, x_1, x_2 with
  | none, PL.N2.FI.c0, x => 0
  | none, PL.N2.FI.c1, x => 1 / 4
  | none, PL.N2.FI.c2, x => 1 / 2
  | none, PL.N2.FI.co i, y => (6 + PL.N2.bb (↑y) i) / 8
  | some val, PL.N2.MI.zero, x => 0
  | some s, PL.N2.MI.half i, y => PL.N2.oo s (some i) y / 2
  | some s, PL.N2.MI.one i, y => PL.N2.oo s (some i) y
  | some s, PL.N2.MI.cube i, y => PL.N2.oo s (some i) y ^ 3
  | some s, PL.N2.MI.mix i j, y => PL.N2.oo s (some i) y * PL.N2.ee s j y
```

Uses: [`PL.N2.Idx`](#def-pl-n2-idx), [`PL.N2.bb`](#def-pl-n2-bb), [`PL.N2.ee`](#def-pl-n2-ee), [`PL.N2.oo`](#def-pl-n2-oo).

<a id="def-pl-n2-turn"></a>
**`PL.N2.turn`** (line 228). `some s` if the element `s ≠ 1` keeps the edge `{v, w}` (a mirror edge), `none` if there is none (a free edge).

```lean
def PL.N2.turn : {V : Type} → (G : Type) → [inst : Group G] → [MulAction G V] → V × V → Option G :=
fun {V : Type} (G : Type) [Group G] [MulAction G V] (p : V × V) ↦
  if h : ∃ (s : G), s ≠ 1 ∧ s(s • p.1, s • p.2) = s(p.1, p.2) then some h.choose else none
```

<a id="def-pl-n2-ta"></a>
**`PL.N2.ta`** (line 232). `τ_l(x) = 2⟨x - (v+w)/2, w - v⟩/|w - v|²` as a form on `E`.

```lean
def PL.N2.ta : {d : ℕ} → (Fin d → ℝ) → (Fin d → ℝ) → Module.Dual ℝ (PT4Fin.Eh d) :=
fun {d : ℕ} (v w : Fin d → ℝ) ↦
  (2 / (w - v) ⬝ᵥ (w - v)) •
    (PL.N2.dt (w - v) ∘ₗ LinearMap.snd ℝ ℝ (Fin d → ℝ) - ((w - v) ⬝ᵥ (1 / 2) • (v + w)) • LinearMap.fst ℝ ℝ (Fin d → ℝ))
```

Uses: [`PL.N2.dt`](#def-pl-n2-dt), [`PT4Fin.Eh`](#def-pt4fin-eh).

<a id="def-pl-n2-nondeg"></a>
**`PL.N2.NonDeg`** (line 236). (eq:B): the second difference of the entries at the first three slopes of a free edge, and at `0, o_i/2, o_i` of a mirror edge, is not 0.

```lean
def PL.N2.NonDeg : {n : ℕ} → {G : Type} → (t : Option G) → (PL.N2.Idx n t → ℝ) → Prop :=
fun {n : ℕ} {G : Type} (x : Option G) (x_1 : PL.N2.Idx n x → ℝ) ↦
  match x, x_1 with
  | none, a => a PL.N2.FI.c0 - 2 * a PL.N2.FI.c1 + a PL.N2.FI.c2 ≠ 0
  | some val, a => ∀ (i : Fin n), a PL.N2.MI.zero - 2 * a (PL.N2.MI.half i) + a (PL.N2.MI.one i) ≠ 0
```

Uses: [`PL.N2.MI`](#def-pl-n2-mi), [`PL.N2.FI`](#def-pl-n2-fi), [`PL.N2.Idx`](#def-pl-n2-idx).

<a id="def-pl-n2-cutdata"></a>
**`PL.N2.CutData`** (line 241). The choices for the cuts: one edge `rep l` with an order of its ends in each orbit of edges `l` of `Γ₀`, an element `mv l` with `l = (mv l) (rep l)`, the vectors `a^r_l` with (eq:B), `κ ∈ (0, 1)` and `ε(y) = (C (1 + |y|²)^k)⁻¹`.

```lean
structure PL.N2.CutData {m n : ℕ} {V : Type} {S : Set (Fin n → ℝ)} (G : Type) [Group G] [MulAction G V]
  (X : ↑S → V → Fin (m + 1) → ℝ) (V0 : Set V) : Type
number of parameters: 9
fields:
  PL.N2.CutData.rep : Sym2 V → V × V
  PL.N2.CutData.mv : Sym2 V → G
  PL.N2.CutData.edge : ∀ (v w : V), PL.N2.Eg X V0 v w → PL.N2.Eg X V0 (self.rep s(v, w)).1 (self.rep s(v, w)).2
  PL.N2.CutData.mv_rep : ∀ (v w : V),
      PL.N2.Eg X V0 v w → s(self.mv s(v, w) • (self.rep s(v, w)).1, self.mv s(v, w) • (self.rep s(v, w)).2) = s(v, w)
  PL.N2.CutData.orbit : ∀ (v w : V), PL.N2.Eg X V0 v w → ∀ (g : G), self.rep s(g • v, g • w) = self.rep s(v, w)
  PL.N2.CutData.a : (p : V × V) → PL.N2.Idx n (PL.N2.turn G p) → Set V → ℝ
  PL.N2.CutData.eqB : ∀ (v w : V),
      PL.N2.Eg X V0 v w →
        ∀ (Z : Set V),
          PL.N2.Fc X Z →
            (self.rep s(v, w)).1 ∈ Z →
              (self.rep s(v, w)).2 ∈ Z →
                PL.N2.NonDeg (PL.N2.turn G (self.rep s(v, w))) fun (r : PL.N2.Idx n (PL.N2.turn G (self.rep s(v, w)))) ↦
                  self.a (self.rep s(v, w)) r Z
  PL.N2.CutData.κ : ℝ
  PL.N2.CutData.κ0 : 0 < self.κ
  PL.N2.CutData.κ1 : self.κ < 1
  PL.N2.CutData.C : ℕ
  PL.N2.CutData.C0 : 0 < self.C
  PL.N2.CutData.k : ℕ
constructor:
  PL.N2.CutData.mk {m n : ℕ} {V : Type} {S : Set (Fin n → ℝ)} {G : Type} [Group G] [MulAction G V]
    {X : ↑S → V → Fin (m + 1) → ℝ} {V0 : Set V} (rep : Sym2 V → V × V) (mv : Sym2 V → G)
    (edge : ∀ (v w : V), PL.N2.Eg X V0 v w → PL.N2.Eg X V0 (rep s(v, w)).1 (rep s(v, w)).2)
    (mv_rep : ∀ (v w : V), PL.N2.Eg X V0 v w → s(mv s(v, w) • (rep s(v, w)).1, mv s(v, w) • (rep s(v, w)).2) = s(v, w))
    (orbit : ∀ (v w : V), PL.N2.Eg X V0 v w → ∀ (g : G), rep s(g • v, g • w) = rep s(v, w))
    (a : (p : V × V) → PL.N2.Idx n (PL.N2.turn G p) → Set V → ℝ)
    (eqB :
      ∀ (v w : V),
        PL.N2.Eg X V0 v w →
          ∀ (Z : Set V),
            PL.N2.Fc X Z →
              (rep s(v, w)).1 ∈ Z →
                (rep s(v, w)).2 ∈ Z →
                  PL.N2.NonDeg (PL.N2.turn G (rep s(v, w))) fun (r : PL.N2.Idx n (PL.N2.turn G (rep s(v, w)))) ↦
                    a (rep s(v, w)) r Z)
    (κ : ℝ) (κ0 : 0 < κ) (κ1 : κ < 1) (C : ℕ) (C0 : 0 < C) (k : ℕ) : PL.N2.CutData G X V0
```

Uses: [`PL.N2.Fc`](#def-pl-n2-fc), [`PL.N2.Eg`](#def-pl-n2-eg), [`PL.N2.Idx`](#def-pl-n2-idx), [`PL.N2.turn`](#def-pl-n2-turn), [`PL.N2.NonDeg`](#def-pl-n2-nondeg).

<a id="def-pl-n2-cutdata-ep"></a>
**`PL.N2.CutData.ep`** (line 260). `ε(y)`.

```lean
def PL.N2.CutData.ep : {m n : ℕ} →
  {G V : Type} →
    [inst : Group G] →
      [inst_1 : MulAction G V] →
        {S : Set (Fin n → ℝ)} → {X : ↑S → V → Fin (m + 1) → ℝ} → {V0 : Set V} → PL.N2.CutData G X V0 → ↑S → ℝ :=
fun {m n : ℕ} {G V : Type} [Group G] [MulAction G V] {S : Set (Fin n → ℝ)} {X : ↑S → V → Fin (m + 1) → ℝ} {V0 : Set V}
    (D : PL.N2.CutData G X V0) (y : ↑S) ↦
  (↑D.C * (1 + PL.N2.nsq ↑y) ^ D.k)⁻¹
```

Uses: [`PL.N2.CutData`](#def-pl-n2-cutdata), [`PL.N2.nsq`](#def-pl-n2-nsq).

<a id="def-pl-n2-cutdata-eo"></a>
**`PL.N2.CutData.Eo`** (line 266). The first formula of (eq:cuts), for an edge `p = (v, w)` with an order of its ends: `E^r_p[y] = Σ_{H ⊃ p} a^r_{p,H} H[y] - ε(y)(1 + κ η_r(y) τ_p[y])`.

```lean
def PL.N2.CutData.Eo : {m n : ℕ} →
  {G V : Type} →
    [inst : Group G] →
      [inst_1 : MulAction G V] →
        [Fintype V] →
          {S : Set (Fin n → ℝ)} →
            [MulAction G ↑S] →
              {X : ↑S → V → Fin (m + 1) → ℝ} →
                {V0 : Set V} →
                  PL.N2.CutData G X V0 →
                    (p : V × V) → PL.N2.Idx n (PL.N2.turn G p) → ↑S → Module.Dual ℝ (PT4Fin.Eh (m + 1)) :=
fun {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G ↑S]
    {X : ↑S → V → Fin (m + 1) → ℝ} {V0 : Set V} (D : PL.N2.CutData G X V0) (p : V × V)
    (r : PL.N2.Idx n (PL.N2.turn G p)) (y : ↑S) ↦
  PL.N2.Ct {Z : Set V | PL.N2.Fc X Z ∧ p.1 ∈ Z ∧ p.2 ∈ Z} (PL.N2.HF (X y)) (LinearMap.fst ℝ ℝ (Fin (m + 1) → ℝ))
    (PL.N2.ta (X y p.1) (X y p.2)) (D.a p r) (D.ep y) (D.κ * PL.N2.slo (PL.N2.turn G p) r y)
```

Uses: [`PL.N2.CutData.ep`](#def-pl-n2-cutdata-ep), [`PL.N2.Fc`](#def-pl-n2-fc), [`PL.N2.CutData`](#def-pl-n2-cutdata), [`PL.N2.HF`](#def-pl-n2-hf), [`PL.N2.Idx`](#def-pl-n2-idx), [`PL.N2.turn`](#def-pl-n2-turn), [`PL.N2.Ct`](#def-pl-n2-ct), [`PT4Fin.Eh`](#def-pt4fin-eh), [`PL.N2.ta`](#def-pl-n2-ta), [`PL.N2.slo`](#def-pl-n2-slo).

<a id="def-pl-n2-cutdata-ec"></a>
**`PL.N2.CutData.Ec`** (line 271). The second formula of (eq:cuts): `E^r_{gl}[y](x) = E^r_l[g⁻¹y](g⁻¹x)` for the chosen edge `l = rep l'` and the chosen `g = mv l'`.

```lean
def PL.N2.CutData.Ec : {m n : ℕ} →
  {G V : Type} →
    [inst : Group G] →
      [inst_1 : MulAction G V] →
        [Fintype V] →
          {S : Set (Fin n → ℝ)} →
            [MulAction G ↑S] →
              {X : ↑S → V → Fin (m + 1) → ℝ} →
                {V0 : Set V} →
                  (D : PL.N2.CutData G X V0) →
                    (G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)) →
                      (l : Sym2 V) → PL.N2.Idx n (PL.N2.turn G (D.rep l)) → ↑S → Module.Dual ℝ (PT4Fin.Eh (m + 1)) :=
fun {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G ↑S]
    {X : ↑S → V → Fin (m + 1) → ℝ} {V0 : Set V} (D : PL.N2.CutData G X V0)
    (ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)) (l : Sym2 V) (r : PL.N2.Idx n (PL.N2.turn G (D.rep l)))
    (y : ↑S) ↦
  D.Eo (D.rep l) r ((D.mv l)⁻¹ • y) ∘ₗ PL.N2.ac ↑(ρ (D.mv l)⁻¹)
```

Uses: [`PL.N2.ac`](#def-pl-n2-ac), [`PL.N2.CutData.Eo`](#def-pl-n2-cutdata-eo), [`PL.N2.CutData`](#def-pl-n2-cutdata), [`PL.N2.Idx`](#def-pl-n2-idx), [`PL.N2.turn`](#def-pl-n2-turn), [`PT4Fin.Eh`](#def-pt4fin-eh).

<a id="def-pl-n2-ap"></a>
**`PL.N2.Ap`** (line 589). The same up to a positive factor: `φ ≈ ψ`.

```lean
def PL.N2.Ap : {E : Type} →
  [inst : AddCommGroup E] → [inst_1 : _root_.Module ℝ E] → Module.Dual ℝ E → Module.Dual ℝ E → Prop :=
fun {E : Type} [AddCommGroup E] [_root_.Module ℝ E] (φ ψ : Module.Dual ℝ E) ↦ ∃ (c : ℝ), 0 < c ∧ φ = c • ψ
```

### File `Library/NamelessSpaces/CutForms.lean`

<a id="def-pl-n2-dt"></a>
**`PL.N2.dt`** (line 50). The form `x ↦ ⟨u, x⟩`.

```lean
def PL.N2.dt : {d : ℕ} → (Fin d → ℝ) → (Fin d → ℝ) →ₗ[ℝ] ℝ :=
fun {d : ℕ} (u : Fin d → ℝ) ↦
  { toFun := fun (x : Fin d → ℝ) ↦ u ⬝ᵥ x, map_add' := PL.N2.dt._proof_1 u, map_smul' := PL.N2.dt._proof_2 u }
```

<a id="def-pl-n2-dl"></a>
**`PL.N2.dl`** (line 56). `δ_c(x) = det(X_{b_1} - X_a, ..., X_{b_{d-1}} - X_a, x - X_a)` for the list `c = (a; b_1, ..., b_{d-1})`, as a form on `E = ℝ × ℝ^d`.

```lean
def PL.N2.dl : {m : ℕ} → {V : Type} → (V → Fin (m + 1) → ℝ) → (Fin (m + 1) → V) → Module.Dual ℝ (PT4Fin.Eh (m + 1)) :=
fun {m : ℕ} {V : Type} (x : V → Fin (m + 1) → ℝ) (c : Fin (m + 1) → V) ↦
  (↑Matrix.detRowAlternating).toLinearMap (Fin.snoc (fun (i : Fin m) ↦ x (c i.succ) - x (c 0)) 0) (Fin.last m) ∘ₗ
    (LinearMap.snd ℝ ℝ (Fin (m + 1) → ℝ) - (LinearMap.fst ℝ ℝ (Fin (m + 1) → ℝ)).smulRight (x (c 0)))
```

Uses: [`PT4Fin.Eh`](#def-pt4fin-eh).

<a id="def-pl-n2-hf"></a>
**`PL.N2.HF`** (line 78). The printed formula: `H_F[y](x) = Σ_{k ∉ F} Σ_c δ_c(x) δ_c(X_k)`, `c` over all lists of `d` names in `F`.

```lean
def PL.N2.HF : {m : ℕ} → {V : Type} → [Fintype V] → (V → Fin (m + 1) → ℝ) → Set V → Module.Dual ℝ (PT4Fin.Eh (m + 1)) :=
fun {m : ℕ} {V : Type} [Fintype V] (x : V → Fin (m + 1) → ℝ) (Z : Set V) ↦
  ∑ k : V,
    if k ∈ Z then 0
    else
      ∑ c : Fin (m + 1) → V, if ∀ (i : Fin (m + 1)), c i ∈ Z then (PL.N2.dl x c) (PT4Fin.hom x k) • PL.N2.dl x c else 0
```

Uses: [`PT4Fin.hom`](#def-pt4fin-hom), [`PT4Fin.Eh`](#def-pt4fin-eh), [`PL.N2.dl`](#def-pl-n2-dl).

<a id="def-pl-n2-ac"></a>
**`PL.N2.ac`** (line 247). The action `g(t, x) = (t, gx)` on `E`.

```lean
def PL.N2.ac : {d : ℕ} → Matrix (Fin d) (Fin d) ℝ → PT4Fin.Eh d →ₗ[ℝ] PT4Fin.Eh d :=
fun {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) ↦ LinearMap.id.prodMap M.mulVecLin
```

Uses: [`PT4Fin.Eh`](#def-pt4fin-eh).

### File `Library/NamelessSpaces/CutStar.lean`

<a id="def-pl-n2-st-gc"></a>
**`PL.N2.St.GC`** (line 36). The group of a carrier acts on the table Z of facets and vertices.

```lean
structure PL.N2.St.GC {G Q A Φ : Type} [Group G] [MulAction G A] [MulAction G Φ] (Z : Φ → A ⊕ G × Q → Prop) : Prop
number of parameters: 8
fields:
  PL.N2.St.GC.zg : ∀ (g : G) (f : Φ) (u : A ⊕ G × Q), Z (g • f) (PT4.Gf.av g u) ↔ Z f u
  PL.N2.St.GC.g2 : ∀ (g : G) (v w w' : G × Q),
      PT4.Jc.Edg Z v w → PT4.Jc.Edg Z v w' → s(PT4.Syd.sh g v, PT4.Syd.sh g w) = s(v, w') → w = w'
  PL.N2.St.GC.g3 : ∀ (g : G) (v w : G × Q),
      PT4.Jc.Edg Z v w →
        s(PT4.Syd.sh g v, PT4.Syd.sh g w) = s(v, w) → ∀ (f : Φ), Z f (Sum.inr v) → Z f (Sum.inr w) → g • f = f
constructor:
  PL.N2.St.GC.mk {G Q A Φ : Type} [Group G] [MulAction G A] [MulAction G Φ] {Z : Φ → A ⊕ G × Q → Prop}
    (zg : ∀ (g : G) (f : Φ) (u : A ⊕ G × Q), Z (g • f) (PT4.Gf.av g u) ↔ Z f u)
    (g2 :
      ∀ (g : G) (v w w' : G × Q),
        PT4.Jc.Edg Z v w → PT4.Jc.Edg Z v w' → s(PT4.Syd.sh g v, PT4.Syd.sh g w) = s(v, w') → w = w')
    (g3 :
      ∀ (g : G) (v w : G × Q),
        PT4.Jc.Edg Z v w →
          s(PT4.Syd.sh g v, PT4.Syd.sh g w) = s(v, w) → ∀ (f : Φ), Z f (Sum.inr v) → Z f (Sum.inr w) → g • f = f) :
    PL.N2.St.GC Z
```

Uses: [`PT4.Gf.av`](#def-pt4-gf-av), [`PT4.Syd.sh`](#def-pt4-syd-sh), [`PT4.Jc.Edg`](#def-pt4-jc-edg).

### File `Library/NamelessSpaces/CutStarA.lean`

<a id="def-pl-n2-st-rrd"></a>
**`PL.N2.St.rrD`** (line 58). The names of the forms at a corner.

```lean
def PL.N2.St.rrD : {D : ℕ} →
  {G N L B : Type} →
    {J : G → Type} →
      {ν : L → Type} →
        (C : PT4.Jc.CombJ D G N L B J) →
          (v : G) → Fin (D + 1) ⊕ (a : J v) × (Fin 3 ⊕ ν (C.ed v a)) → N ⊕ (l : L) × (Fin 3 ⊕ ν l) :=
fun {D : ℕ} {G N L B : Type} {J : G → Type} {ν : L → Type} (C : PT4.Jc.CombJ D G N L B J) (v : G)
    (x : Fin (D + 1) ⊕ (a : J v) × (Fin 3 ⊕ ν (C.ed v a))) ↦
  match x with
  | Sum.inl m => Sum.inl (C.Hv v m)
  | Sum.inr ⟨a, r⟩ => Sum.inr ⟨C.ed v a, r⟩
```

Uses: [`PT4.Jc.CombJ`](#def-pt4-jc-combj).

<a id="def-pl-n2-st-zfd"></a>
**`PL.N2.St.zfD`** (line 63). The zeros at the vertices outside `V_0`.

```lean
def PL.N2.St.zfD : {D : ℕ} →
  {G N L B : Type} →
    {J : G → Type} → {ν : L → Type} → PT4.Jc.CombJ D G N L B J → N ⊕ (l : L) × (Fin 3 ⊕ ν l) → B → Prop :=
fun {D : ℕ} {G N L B : Type} {J : G → Type} {ν : L → Type} (C : PT4.Jc.CombJ D G N L B J)
    (x : N ⊕ (l : L) × (Fin 3 ⊕ ν l)) (x_1 : B) ↦
  match x, x_1 with
  | Sum.inl n, b => C.Zn n b
  | Sum.inr val, x => False
```

Uses: [`PT4.Jc.CombJ`](#def-pt4-jc-combj).

<a id="def-pl-n2-st-cutd"></a>
**`PL.N2.St.cutD`** (line 68). All forms of the cut cone; `ka l r` is the lean of the cut r of the edge l.

```lean
def PL.N2.St.cutD : {D : ℕ} →
  {G N L B : Type} →
    {J : G → Type} →
      {ν : L → Type} →
        PT4.Jc.CombJ D G N L B J →
          ((l : L) → Fin 3 ⊕ ν l → Fin D → ℝ) →
            (N → PT4.Dm.EV (D + 2)) →
              PT4.Dm.EV (D + 2) →
                ℝ → ((l : L) → Fin 3 ⊕ ν l → PT4.Dm.EV (D + 2)) → N ⊕ (l : L) × (Fin 3 ⊕ ν l) → PT4.Dm.EV (D + 2) :=
fun {D : ℕ} {G N L B : Type} {J : G → Type} {ν : L → Type} (C : PT4.Jc.CombJ D G N L B J)
    (T : (l : L) → Fin 3 ⊕ ν l → Fin D → ℝ) (H : N → PT4.Dm.EV (D + 2)) (s : PT4.Dm.EV (D + 2)) (e : ℝ)
    (ka : (l : L) → Fin 3 ⊕ ν l → PT4.Dm.EV (D + 2)) (x : N ⊕ (l : L) × (Fin 3 ⊕ ν l)) ↦
  match x with
  | Sum.inl n => H n
  | Sum.inr ⟨l, r⟩ => ∑ i : Fin D, T l r i • H (C.tri l i) - e • (s + ka l r)
```

Uses: [`PT4.Jc.CombJ`](#def-pt4-jc-combj), [`PT4.Dm.EV`](#def-pt4-dm-ev).

### File `Library/NamelessSpaces/CutStarB.lean`

<a id="def-pl-n2-st-xk"></a>
**`PL.N2.St.xK`** (line 113). The vertices of `K_y`: the vertices of `X_y` outside `V_0`, and the vertices `w v a` of the facets `P_v`.

```lean
def PL.N2.St.xK : {D : ℕ} →
  {G B : Type} →
    {V : G → Type} →
      (B → PT4.Dm.EV (D + 2)) → ((v : G) → V v → PT4.Dm.EV (D + 2)) → B ⊕ (v : G) × V v → PT4.Dm.EV (D + 2) :=
fun {D : ℕ} {G B : Type} {V : G → Type} (f : B → PT4.Dm.EV (D + 2)) (w : (v : G) → V v → PT4.Dm.EV (D + 2)) ↦
  Sum.elim f fun (p : (v : G) × V v) ↦ w p.fst p.snd
```

Uses: [`PT4.Dm.EV`](#def-pt4-dm-ev).

<a id="def-pl-n2-st-zk"></a>
**`PL.N2.St.ZK`** (line 116). The table of `K_y`; it contains no number of the point `y`.

```lean
def PL.N2.St.ZK : {D : ℕ} →
  {G N L B : Type} →
    {J : G → Type} →
      {ν : L → Type} →
        {V : G → Type} →
          (C : PT4.Jc.CombJ D G N L B J) →
            ((v : G) → V v → Fin (D + 1) ⊕ (a : J v) × (Fin 3 ⊕ ν (C.ed v a)) → Prop) →
              (N ⊕ (l : L) × (Fin 3 ⊕ ν l)) ⊕ G → B ⊕ (v : G) × V v → Prop :=
fun {D : ℕ} {G N L B : Type} {J : G → Type} {ν : L → Type} {V : G → Type} (C : PT4.Jc.CombJ D G N L B J)
    (inc : (v : G) → V v → Fin (D + 1) ⊕ (a : J v) × (Fin 3 ⊕ ν (C.ed v a)) → Prop)
    (x : (N ⊕ (l : L) × (Fin 3 ⊕ ν l)) ⊕ G) (x_1 : B ⊕ (v : G) × V v) ↦
  match x, x_1 with
  | Sum.inl p, Sum.inl b => PL.N2.St.zfD C p b
  | Sum.inl p, Sum.inr x =>
    ∃ (i : Fin (D + 1) ⊕ (a : J x.fst) × (Fin 3 ⊕ ν (C.ed x.fst a))), PL.N2.St.rrD C x.fst i = p ∧ inc x.fst x.snd i
  | Sum.inr val, Sum.inl val_1 => False
  | Sum.inr v, Sum.inr x => v = x.fst
```

Uses: [`PT4.Jc.CombJ`](#def-pt4-jc-combj), [`PL.N2.St.zfD`](#def-pl-n2-st-zfd), [`PL.N2.St.rrD`](#def-pl-n2-st-rrd).

### File `Library/NamelessSpaces/CutStarC.lean`

<a id="def-pl-n2-st-orbo"></a>
**`PL.N2.St.orbO`** (line 147). The orbit of an edge.

```lean
def PL.N2.St.orbO : (G : Type) →
  {L : Type} → [inst : Group G] → [inst_1 : MulAction G L] → L → MulAction.orbitRel.Quotient G L :=
fun (G : Type) {L : Type} [Group G] [MulAction G L] (l : L) ↦ ⟦l⟧
```

<a id="def-pl-n2-st-cuts"></a>
**`PL.N2.St.cutS`** (line 156). The cuts `E^r_l[y] = sum a^r_{l,H} H[y] - eps(y) (1 + kappa eta_r(y) tau_l[y])` together with the facet forms.

```lean
def PL.N2.St.cutS : {D : ℕ} →
  {G Q N L B st : Type} →
    [inst : Group G] →
      [inst_1 : MulAction G L] →
        {μ : MulAction.orbitRel.Quotient G L → Type} →
          {J : Q → Type} →
            {E0 H0 : Finset (MvPolynomial st ℚ)} →
              (PT4.Jc.CombJ D (G × Q) N L B fun (v : G × Q) ↦ J v.2) →
                ((o : MulAction.orbitRel.Quotient G L) → Fin 3 ⊕ μ o → Fin D → ℝ) →
                  (↑(PT4.Ari.Basic E0 H0) → N → PT4.Dm.EV (D + 2)) →
                    PT4.Dm.EV (D + 2) →
                      (↑(PT4.Ari.Basic E0 H0) → L → PT4.Dm.EV (D + 2)) →
                        (↑(PT4.Ari.Basic E0 H0) → (l : L) → Fin 3 ⊕ μ (PL.N2.St.orbO G l) → ℝ) →
                          ℝ →
                            (↑(PT4.Ari.Basic E0 H0) → ℝ) →
                              ↑(PT4.Ari.Basic E0 H0) →
                                N ⊕ (l : L) × (Fin 3 ⊕ μ (PL.N2.St.orbO G l)) → PT4.Dm.EV (D + 2) :=
fun {D : ℕ} {G Q N L B st : Type} [Group G] [MulAction G L] {μ : MulAction.orbitRel.Quotient G L → Type} {J : Q → Type}
    {E0 H0 : Finset (MvPolynomial st ℚ)} (C : PT4.Jc.CombJ D (G × Q) N L B fun (v : G × Q) ↦ J v.2)
    (Tb : (o : MulAction.orbitRel.Quotient G L) → Fin 3 ⊕ μ o → Fin D → ℝ)
    (H : ↑(PT4.Ari.Basic E0 H0) → N → PT4.Dm.EV (D + 2)) (s : PT4.Dm.EV (D + 2))
    (th : ↑(PT4.Ari.Basic E0 H0) → L → PT4.Dm.EV (D + 2))
    (w : ↑(PT4.Ari.Basic E0 H0) → (l : L) → Fin 3 ⊕ μ (PL.N2.St.orbO G l) → ℝ) (κ : ℝ) (ε : ↑(PT4.Ari.Basic E0 H0) → ℝ)
    (y : ↑(PT4.Ari.Basic E0 H0)) ↦
  PL.N2.St.cutD C (fun (l : L) ↦ Tb (PL.N2.St.orbO G l)) (H y) s (ε y) fun (l : L) (r : Fin 3 ⊕ μ (PL.N2.St.orbO G l)) ↦
    (κ * w y l r) • th y l
```

Uses: [`PT4.Ari.Basic`](#def-pt4-ari-basic), [`PL.N2.St.cutD`](#def-pl-n2-st-cutd), [`PT4.Dm.EV`](#def-pt4-dm-ev), [`PT4.Jc.CombJ`](#def-pt4-jc-combj), [`PL.N2.St.orbO`](#def-pl-n2-st-orbo).

<a id="def-pl-n2-st-concl"></a>
**`PL.N2.St.Concl`** (line 161). THE CONCLUSION OF THE LEMMA for one choice of the vectors, of kappa and of the function eps.

```lean
def PL.N2.St.Concl : {D : ℕ} →
  {G Q N L B st : Type} →
    [inst : Group G] →
      [Fintype G] →
        [Fintype Q] →
          [Fintype N] →
            [Fintype L] →
              [Fintype B] →
                [inst_6 : MulAction G L] →
                  {μ : MulAction.orbitRel.Quotient G L → Type} →
                    [(o : MulAction.orbitRel.Quotient G L) → Fintype (μ o)] →
                      {J : Q → Type} →
                        [(q : Q) → Fintype (J q)] →
                          {E0 H0 : Finset (MvPolynomial st ℚ)} →
                            (PT4.Jc.CombJ D (G × Q) N L B fun (v : G × Q) ↦ J v.2) →
                              ((o : MulAction.orbitRel.Quotient G L) → Fin 3 ⊕ μ o → Fin D → ℝ) →
                                (↑(PT4.Ari.Basic E0 H0) → N → PT4.Dm.EV (D + 2)) →
                                  PT4.Dm.EV (D + 2) →
                                    (↑(PT4.Ari.Basic E0 H0) → B → PT4.Dm.EV (D + 2)) →
                                      (↑(PT4.Ari.Basic E0 H0) → L → PT4.Dm.EV (D + 2)) →
                                        (↑(PT4.Ari.Basic E0 H0) → (l : L) → Fin 3 ⊕ μ (PL.N2.St.orbO G l) → ℝ) →
                                          ℝ → (↑(PT4.Ari.Basic E0 H0) → ℝ) → Prop :=
fun {D : ℕ} {G Q N L B st : Type} [Group G] [Fintype G] [Fintype Q] [Fintype N] [Fintype L] [Fintype B] [MulAction G L]
    {μ : MulAction.orbitRel.Quotient G L → Type} [(o : MulAction.orbitRel.Quotient G L) → Fintype (μ o)] {J : Q → Type}
    [(q : Q) → Fintype (J q)] {E0 H0 : Finset (MvPolynomial st ℚ)}
    (C : PT4.Jc.CombJ D (G × Q) N L B fun (v : G × Q) ↦ J v.2)
    (Tb : (o : MulAction.orbitRel.Quotient G L) → Fin 3 ⊕ μ o → Fin D → ℝ)
    (H : ↑(PT4.Ari.Basic E0 H0) → N → PT4.Dm.EV (D + 2)) (s : PT4.Dm.EV (D + 2))
    (f : ↑(PT4.Ari.Basic E0 H0) → B → PT4.Dm.EV (D + 2)) (th : ↑(PT4.Ari.Basic E0 H0) → L → PT4.Dm.EV (D + 2))
    (w : ↑(PT4.Ari.Basic E0 H0) → (l : L) → Fin 3 ⊕ μ (PL.N2.St.orbO G l) → ℝ) (κ : ℝ)
    (ε : ↑(PT4.Ari.Basic E0 H0) → ℝ) ↦
  (∃ (V : G × Q → Type) (x : (v : G × Q) → Fintype (V v)) (x_1 :
      ↑(PT4.Ari.Basic E0 H0) → (v : G × Q) → V v → PT4.Dm.EV (D + 2)) (inc :
      (v : G × Q) → V v → Fin (D + 1) ⊕ (a : J v.2) × (Fin 3 ⊕ μ (PL.N2.St.orbO G (C.ed v a))) → Prop),
      ∀ (y : ↑(PT4.Ari.Basic E0 H0)),
        PT4.Dm.Pol (PL.N2.St.xK (f y) (x_1 y))
            (Sum.elim (PL.N2.St.cutS C Tb H s th w κ ε y) (PT4.Jc.capJ C (H y) s (ε y))) ∧
          ∀ (p : (N ⊕ (l : L) × (Fin 3 ⊕ μ (PL.N2.St.orbO G l))) ⊕ G × Q) (z : B ⊕ (v : G × Q) × V v),
            Sum.elim (PL.N2.St.cutS C Tb H s th w κ ε y) (PT4.Jc.capJ C (H y) s (ε y)) p ⬝ᵥ
                  PL.N2.St.xK (f y) (x_1 y) z =
                0 ↔
              PL.N2.St.ZK C inc p z) ∧
    (∀ (y : ↑(PT4.Ari.Basic E0 H0)) (v : G × Q),
        (PT4.Dm.Star (PT4.Jc.capJ C (H y) s (ε y) v)
            fun (i : Fin (D + 1) ⊕ (a : J v.2) × (Fin 3 ⊕ μ (PL.N2.St.orbO G (C.ed v a)))) ↦
            PL.N2.St.cutS C Tb H s th w κ ε y (PL.N2.St.rrD C v i)) ∧
          ∀ (z : Fin (D + 2) → ℝ),
            z ≠ 0 →
              PT4.Jc.capJ C (H y) s (ε y) v ⬝ᵥ z ≤ 0 →
                (∀ (i : Fin (D + 1) ⊕ (a : J v.2) × (Fin 3 ⊕ μ (PL.N2.St.orbO G (C.ed v a)))),
                    0 ≤ PL.N2.St.cutS C Tb H s th w κ ε y (PL.N2.St.rrD C v i) ⬝ᵥ z) →
                  0 < s ⬝ᵥ z ∧
                    (∀ (p : N ⊕ (l : L) × (Fin 3 ⊕ μ (PL.N2.St.orbO G l))),
                        (∀ (i : Fin (D + 1) ⊕ (a : J v.2) × (Fin 3 ⊕ μ (PL.N2.St.orbO G (C.ed v a)))),
                            PL.N2.St.rrD C v i ≠ p) →
                          0 < PL.N2.St.cutS C Tb H s th w κ ε y p ⬝ᵥ z) ∧
                      ∀ (v' : G × Q), v' ≠ v → 0 < PT4.Jc.capJ C (H y) s (ε y) v' ⬝ᵥ z) ∧
      ∀ (v : G × Q) (M B' k' : ℕ),
        PT4.Syd.FServedG True B' k' E0 H0 M (fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ PT4.Jc.capJ C (H y) s (ε y) v)
          fun (y : ↑(PT4.Ari.Basic E0 H0)) (i : Fin (D + 1) ⊕ (a : J v.2) × (Fin 3 ⊕ μ (PL.N2.St.orbO G (C.ed v a)))) ↦
          PL.N2.St.cutS C Tb H s th w κ ε y (PL.N2.St.rrD C v i)
```

Uses: [`PT4.Ari.Basic`](#def-pt4-ari-basic), [`PT4.Dm.Star`](#def-pt4-dm-star), [`PT4.Jc.CombJ`](#def-pt4-jc-combj), [`PL.N2.St.xK`](#def-pl-n2-st-xk), [`PT4.Dm.EV`](#def-pt4-dm-ev), [`PT4.Dm.Pol`](#def-pt4-dm-pol), [`PL.N2.St.ZK`](#def-pl-n2-st-zk), [`PT4.Jc.capJ`](#def-pt4-jc-capj), [`PT4.Syd.FServedG`](#def-pt4-syd-fservedg), [`PL.N2.St.rrD`](#def-pl-n2-st-rrd), [`PL.N2.St.cutS`](#def-pl-n2-st-cuts), [`PL.N2.St.orbO`](#def-pl-n2-st-orbo).

### File `Library/NamelessSpaces/CutStarG.lean`

<a id="def-pl-n2-st-lsd"></a>
**`PL.N2.St.LSD`** (line 56). The forms of the limit star of a corner: `t_m`, and `sum_i a^r_i t_(q i) - 1` for each edge number a and each row r of that edge.

```lean
def PL.N2.St.LSD : {D : ℕ} →
  {J : Type} →
    {ρ : J → Type} →
      (J → Fin D → Fin (D + 1)) →
        ((a : J) → Fin 3 ⊕ ρ a → Fin D → ℝ) → Fin (D + 1) ⊕ (a : J) × (Fin 3 ⊕ ρ a) → PT4.Dm.EV (D + 2) :=
fun {D : ℕ} {J : Type} {ρ : J → Type} (q : J → Fin D → Fin (D + 1)) (τ : (a : J) → Fin 3 ⊕ ρ a → Fin D → ℝ)
    (x : Fin (D + 1) ⊕ (a : J) × (Fin 3 ⊕ ρ a)) ↦
  match x with
  | Sum.inl m => Pi.single m.castSucc 1
  | Sum.inr ⟨a, r⟩ => ∑ i : Fin D, τ a r i • Pi.single (q a i).castSucc 1 - Pi.single (Fin.last (D + 1)) 1
```

Uses: [`PT4.Dm.EV`](#def-pt4-dm-ev).

### File `Library/NamelessSpaces/EveryReal.lean`

<a id="def-pl-n2-coneover"></a>
**`PL.N2.ConeOver`** (line 28). The cone over a polytope in `E`, with the vertex vectors `x a` and with exactly the facets given by the forms `f φ`.

```lean
structure PL.N2.ConeOver {E U Φ : Type} [AddCommGroup E] [_root_.Module ℝ E] [Fintype U] (x : U → E)
  (f : Φ → Module.Dual ℝ E) : Prop
number of parameters: 8
fields:
  PL.N2.ConeOver.nonneg : ∀ (φ : Φ) (a : U), 0 ≤ (f φ) (x a)
  PL.N2.ConeOver.pointed : ∃ (l : Module.Dual ℝ E), ∀ (a : U), 0 < l (x a)
  PL.N2.ConeOver.span : Submodule.span ℝ (Set.range x) = ⊤
  PL.N2.ConeOver.cone : ∀ (z : E),
      (∀ (φ : Φ), 0 ≤ (f φ) z) → ∃ (c : U → ℝ), (∀ (a : U), 0 ≤ c a) ∧ z = ∑ a : U, c a • x a
  PL.N2.ConeOver.vertex : ∀ (a : U), ∃ (l : Module.Dual ℝ E), l (x a) = 0 ∧ ∀ (b : U), b ≠ a → 0 < l (x b)
  PL.N2.ConeOver.facet : ∀ (φ : Φ),
      f φ ≠ 0 ∧ ∀ (l : Module.Dual ℝ E), (∀ (a : U), (f φ) (x a) = 0 → l (x a) = 0) → ∃ (c : ℝ), l = c • f φ
  PL.N2.ConeOver.distinct : ∀ (φ ψ : Φ), φ ≠ ψ → ∀ (c : ℝ), f ψ ≠ c • f φ
constructor:
  PL.N2.ConeOver.mk {E U Φ : Type} [AddCommGroup E] [_root_.Module ℝ E] [Fintype U] {x : U → E}
    {f : Φ → Module.Dual ℝ E} (nonneg : ∀ (φ : Φ) (a : U), 0 ≤ (f φ) (x a))
    (pointed : ∃ (l : Module.Dual ℝ E), ∀ (a : U), 0 < l (x a)) (span : Submodule.span ℝ (Set.range x) = ⊤)
    (cone : ∀ (z : E), (∀ (φ : Φ), 0 ≤ (f φ) z) → ∃ (c : U → ℝ), (∀ (a : U), 0 ≤ c a) ∧ z = ∑ a : U, c a • x a)
    (vertex : ∀ (a : U), ∃ (l : Module.Dual ℝ E), l (x a) = 0 ∧ ∀ (b : U), b ≠ a → 0 < l (x b))
    (facet :
      ∀ (φ : Φ), f φ ≠ 0 ∧ ∀ (l : Module.Dual ℝ E), (∀ (a : U), (f φ) (x a) = 0 → l (x a) = 0) → ∃ (c : ℝ), l = c • f φ)
    (distinct : ∀ (φ ψ : Φ), φ ≠ ψ → ∀ (c : ℝ), f ψ ≠ c • f φ) : PL.N2.ConeOver x f
```

<a id="def-pl-n2-hosts"></a>
**`PL.N2.Hosts`** (line 38). HOSTS for the family of stars `(h_y; (p_{i,y}))`, `y ∈ S`, and the number `N`: (H1)-(H3) of Section "What we use from the companion paper".

```lean
structure PL.N2.Hosts {m n : ℕ} (S : Set (Fin n → ℝ)) {I : Type} (h : ↑S → Module.Dual ℝ (PT4Fin.Eh (m + 1)))
  (p : I → ↑S → Module.Dual ℝ (PT4Fin.Eh (m + 1))) (N : ℕ) : Type 1
number of parameters: 7
fields:
  PL.N2.Hosts.U : Type
  PL.N2.Hosts.fU : Fintype self.U
  PL.N2.Hosts.K : Type
  PL.N2.Hosts.fK : Fintype self.K
  PL.N2.Hosts.R : ↑S → self.U → PT4Fin.Eh (m + 1)
  PL.N2.Hosts.q : ↑S → self.K → Module.Dual ℝ (PT4Fin.Eh (m + 1))
  PL.N2.Hosts.inc : Option I ⊕ self.K → self.U → Prop
  PL.N2.Hosts.many : N ≤ Fintype.card self.U
  PL.N2.Hosts.cone : ∀ (y : ↑S),
      PL.N2.ConeOver (self.R y) (Sum.elim (fun (o : Option I) ↦ o.elim (-h y) fun (i : I) ↦ p i y) (self.q y))
  PL.N2.Hosts.table : ∀ (y : ↑S) (f : Option I ⊕ self.K) (a : self.U),
      (Sum.elim (fun (o : Option I) ↦ o.elim (-h y) fun (i : I) ↦ p i y) (self.q y) f) (self.R y a) = 0 ↔ self.inc f a
  PL.N2.Hosts.reg : ∃ (c : ↑S → self.U → ℝ),
      (∀ (y : ↑S) (a : self.U), 0 < c y a) ∧
        ∀ (a : self.U),
          (PT4.G.Reg Subtype.val fun (y : { x : Fin n → ℝ // x ∈ S }) ↦ (c y a • self.R y a).1) ∧
            ∀ (k : Fin (m + 1)), PT4.G.Reg Subtype.val fun (y : { x : Fin n → ℝ // x ∈ S }) ↦ (c y a • self.R y a).2 k
  PL.N2.Hosts.H2q : ∀ (y : ↑S) (k : self.K) (z : PT4Fin.Eh (m + 1)),
      (h y) z = 0 → (∀ (i : I), 0 ≤ (p i y) z) → 0 ≤ (self.q y k) z
  PL.N2.Hosts.H2v : ∀ (y : ↑S) (a a' : self.U),
      (h y) (self.R y a) = 0 → (∀ (i : I), (p i y) (self.R y a) = 0 → (p i y) (self.R y a') = 0) → a' = a
  PL.N2.Hosts.H3 : ∀ (w : self.U → PT4Fin.Eh (m + 1)) (t : self.K → Module.Dual ℝ (PT4Fin.Eh (m + 1))),
      (∀ (k : self.K) (a : self.U), 0 ≤ (t k) (w a) ∧ ((t k) (w a) = 0 ↔ self.inc (Sum.inr k) a)) →
        ∃ (y : ↑S) (Ψ : PT4Fin.Eh (m + 1) ≃ₗ[ℝ] PT4Fin.Eh (m + 1)),
          ∀ (a : self.U), ∃ (c : ℝ), 0 < c ∧ Ψ (self.R y a) = c • w a
constructor:
  PL.N2.Hosts.mk {m n : ℕ} {S : Set (Fin n → ℝ)} {I : Type} {h : ↑S → Module.Dual ℝ (PT4Fin.Eh (m + 1))}
    {p : I → ↑S → Module.Dual ℝ (PT4Fin.Eh (m + 1))} {N : ℕ} (U : Type) [fU : Fintype U] (K : Type) [fK : Fintype K]
    (R : ↑S → U → PT4Fin.Eh (m + 1)) (q : ↑S → K → Module.Dual ℝ (PT4Fin.Eh (m + 1))) (inc : Option I ⊕ K → U → Prop)
    (many : N ≤ Fintype.card U)
    (cone : ∀ (y : ↑S), PL.N2.ConeOver (R y) (Sum.elim (fun (o : Option I) ↦ o.elim (-h y) fun (i : I) ↦ p i y) (q y)))
    (table :
      ∀ (y : ↑S) (f : Option I ⊕ K) (a : U),
        (Sum.elim (fun (o : Option I) ↦ o.elim (-h y) fun (i : I) ↦ p i y) (q y) f) (R y a) = 0 ↔ inc f a)
    (reg :
      ∃ (c : ↑S → U → ℝ),
        (∀ (y : ↑S) (a : U), 0 < c y a) ∧
          ∀ (a : U),
            (PT4.G.Reg Subtype.val fun (y : { x : Fin n → ℝ // x ∈ S }) ↦ (c y a • R y a).1) ∧
              ∀ (k : Fin (m + 1)), PT4.G.Reg Subtype.val fun (y : { x : Fin n → ℝ // x ∈ S }) ↦ (c y a • R y a).2 k)
    (H2q : ∀ (y : ↑S) (k : K) (z : PT4Fin.Eh (m + 1)), (h y) z = 0 → (∀ (i : I), 0 ≤ (p i y) z) → 0 ≤ (q y k) z)
    (H2v : ∀ (y : ↑S) (a a' : U), (h y) (R y a) = 0 → (∀ (i : I), (p i y) (R y a) = 0 → (p i y) (R y a') = 0) → a' = a)
    (H3 :
      ∀ (w : U → PT4Fin.Eh (m + 1)) (t : K → Module.Dual ℝ (PT4Fin.Eh (m + 1))),
        (∀ (k : K) (a : U), 0 ≤ (t k) (w a) ∧ ((t k) (w a) = 0 ↔ inc (Sum.inr k) a)) →
          ∃ (y : ↑S) (Ψ : PT4Fin.Eh (m + 1) ≃ₗ[ℝ] PT4Fin.Eh (m + 1)),
            ∀ (a : U), ∃ (c : ℝ), 0 < c ∧ Ψ (R y a) = c • w a) :
    PL.N2.Hosts S h p N
```

Uses: [`PL.N2.ConeOver`](#def-pl-n2-coneover), [`PT4Fin.Eh`](#def-pt4fin-eh), [`PT4.G.Reg`](#def-pt4-g-reg).

<a id="def-pl-n2-fn"></a>
**`PL.N2.FN`** (line 64). The names of the facet forms and of the cuts: a set `Z` of names (a facet of `X_y`), or an edge `l` and the name `r` of a slope (the cut `E^r_l`).

```lean
@[reducible] def PL.N2.FN : {m n : ℕ} →
  {G V : Type} →
    [inst : Group G] →
      [inst_1 : MulAction G V] →
        {S : Set (Fin n → ℝ)} → {X : ↑S → V → Fin (m + 1) → ℝ} → {V0 : Set V} → PL.N2.CutData G X V0 → Type :=
fun {m n : ℕ} {G V : Type} [Group G] [MulAction G V] {S : Set (Fin n → ℝ)} {X : ↑S → V → Fin (m + 1) → ℝ} {V0 : Set V}
    (D : PL.N2.CutData G X V0) ↦
  Set V ⊕ (l : Sym2 V) × PL.N2.Idx n (PL.N2.turn G (D.rep l))
```

Uses: [`PL.N2.CutData`](#def-pl-n2-cutdata), [`PL.N2.Idx`](#def-pl-n2-idx), [`PL.N2.turn`](#def-pl-n2-turn).

<a id="def-pl-n2-in"></a>
**`PL.N2.IN`** (line 67). `I_u`: the `d` facet forms at `u` and all `E^r_l` with `u ∈ l`.

```lean
def PL.N2.IN : {m n : ℕ} →
  {G V : Type} →
    [inst : Group G] →
      [inst_1 : MulAction G V] →
        {S : Set (Fin n → ℝ)} →
          {X : ↑S → V → Fin (m + 1) → ℝ} → {V0 : Set V} → (D : PL.N2.CutData G X V0) → V → Set (PL.N2.FN D) :=
fun {m n : ℕ} {G V : Type} [Group G] [MulAction G V] {S : Set (Fin n → ℝ)} {X : ↑S → V → Fin (m + 1) → ℝ} {V0 : Set V}
    (D : PL.N2.CutData G X V0) (u : V) ↦
  {p : PL.N2.FN D |
    match p with
    | Sum.inl Z => PL.N2.Fc X Z ∧ u ∈ Z
    | Sum.inr q => u ∈ q.fst ∧ ∃ (v : V) (w : V), PL.N2.Eg X V0 v w ∧ q.fst = s(v, w)}
```

Uses: [`PL.N2.CutData`](#def-pl-n2-cutdata), [`PL.N2.Fc`](#def-pl-n2-fc), [`PL.N2.Eg`](#def-pl-n2-eg), [`PL.N2.Idx`](#def-pl-n2-idx), [`PL.N2.turn`](#def-pl-n2-turn), [`PL.N2.FN`](#def-pl-n2-fn).

<a id="def-pl-n2-fm"></a>
**`PL.N2.fm`** (line 72). The form with the name `p` at the point `y`.

```lean
def PL.N2.fm : {m n : ℕ} →
  {G V : Type} →
    [inst : Group G] →
      [inst_1 : MulAction G V] →
        [Fintype V] →
          {S : Set (Fin n → ℝ)} →
            [MulAction G ↑S] →
              {X : ↑S → V → Fin (m + 1) → ℝ} →
                {V0 : Set V} →
                  (G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)) →
                    (D : PL.N2.CutData G X V0) → PL.N2.FN D → ↑S → Module.Dual ℝ (PT4Fin.Eh (m + 1)) :=
fun {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G ↑S]
    {X : ↑S → V → Fin (m + 1) → ℝ} {V0 : Set V} (ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ))
    (D : PL.N2.CutData G X V0) (x : PL.N2.FN D) (x_1 : ↑S) ↦
  match x, x_1 with
  | Sum.inl Z, y => PL.N2.HF (X y) Z
  | Sum.inr q, y => D.Ec ρ q.fst q.snd y
```

Uses: [`PL.N2.CutData`](#def-pl-n2-cutdata), [`PL.N2.HF`](#def-pl-n2-hf), [`PL.N2.CutData.Ec`](#def-pl-n2-cutdata-ec), [`PL.N2.Idx`](#def-pl-n2-idx), [`PL.N2.turn`](#def-pl-n2-turn), [`PT4Fin.Eh`](#def-pt4fin-eh), [`PL.N2.FN`](#def-pl-n2-fn).

<a id="def-pl-n2-hv"></a>
**`PL.N2.hv`** (line 77). `h_u[y] = Σ_{H ∋ u} H[y] - ε(y) ω`.

```lean
def PL.N2.hv : {m n : ℕ} →
  {G V : Type} →
    [inst : Group G] →
      [inst_1 : MulAction G V] →
        [Fintype V] →
          {S : Set (Fin n → ℝ)} →
            {X : ↑S → V → Fin (m + 1) → ℝ} →
              {V0 : Set V} → PL.N2.CutData G X V0 → ℕ → V → ↑S → Module.Dual ℝ (PT4Fin.Eh (m + 1)) :=
fun {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} {X : ↑S → V → Fin (m + 1) → ℝ}
    {V0 : Set V} (D : PL.N2.CutData G X V0) (ω : ℕ) (u : V) (y : ↑S) ↦
  (∑ Z : Set V, if PL.N2.Fc X Z ∧ u ∈ Z then PL.N2.HF (X y) Z else 0) -
    (D.ep y * ↑ω) • LinearMap.fst ℝ ℝ (Fin (m + 1) → ℝ)
```

Uses: [`PL.N2.CutData.ep`](#def-pl-n2-cutdata-ep), [`PL.N2.Fc`](#def-pl-n2-fc), [`PL.N2.HF`](#def-pl-n2-hf), [`PL.N2.CutData`](#def-pl-n2-cutdata), [`PT4Fin.Eh`](#def-pt4fin-eh).

<a id="def-pl-n2-hostsys"></a>
**`PL.N2.HostSys`** (line 81). One vertex `base o` in each orbit `o` of `V₀`, and hosts for the family `σ_v`, `v = base o`.

```lean
structure PL.N2.HostSys {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)}
  [MulAction G ↑S] {X : ↑S → V → Fin (m + 1) → ℝ} {V0 : Set V} (ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ))
  (D : PL.N2.CutData G X V0) (ω N : ℕ) : Type 1
number of parameters: 15
fields:
  PL.N2.HostSys.O : Type
  PL.N2.HostSys.fO : Fintype self.O
  PL.N2.HostSys.base : self.O → V
  PL.N2.HostSys.base_mem : ∀ (o : self.O), self.base o ∈ V0
  PL.N2.HostSys.orb : ∀ u ∈ V0, ∃ (g : G) (o : self.O), g • self.base o = u
  PL.N2.HostSys.orb_uniq : ∀ (g : G) (o o' : self.O), g • self.base o = self.base o' → o = o'
  PL.N2.HostSys.host : (o : self.O) →
      PL.N2.Hosts S (PL.N2.hv D ω (self.base o)) (fun (p : ↑(PL.N2.IN D (self.base o))) (y : ↑S) ↦ PL.N2.fm ρ D (↑p) y)
        N
constructor:
  PL.N2.HostSys.mk {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G ↑S]
    {X : ↑S → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
    {D : PL.N2.CutData G X V0} {ω N : ℕ} (O : Type) [fO : Fintype O] (base : O → V) (base_mem : ∀ (o : O), base o ∈ V0)
    (orb : ∀ u ∈ V0, ∃ (g : G) (o : O), g • base o = u) (orb_uniq : ∀ (g : G) (o o' : O), g • base o = base o' → o = o')
    (host :
      (o : O) →
        PL.N2.Hosts S (PL.N2.hv D ω (base o)) (fun (p : ↑(PL.N2.IN D (base o))) (y : ↑S) ↦ PL.N2.fm ρ D (↑p) y) N) :
    PL.N2.HostSys ρ D ω N
```

Uses: [`PL.N2.fm`](#def-pl-n2-fm), [`PL.N2.CutData`](#def-pl-n2-cutdata), [`PL.N2.IN`](#def-pl-n2-in), [`PL.N2.hv`](#def-pl-n2-hv), [`PL.N2.Hosts`](#def-pl-n2-hosts), [`PL.N2.FN`](#def-pl-n2-fn).

<a id="def-pl-n2-nm"></a>
**`PL.N2.Nm`** (line 95). The names of the vertices of `P_y`: the vertices of `X_y` outside `V₀`, and the names `(gv, a)` with a vertex `a` of the host at `v = base o`.

```lean
@[reducible] def PL.N2.Nm : {m n : ℕ} →
  {G V : Type} →
    [inst : Group G] →
      [inst_1 : MulAction G V] →
        [inst_2 : Fintype V] →
          {S : Set (Fin n → ℝ)} →
            [inst_3 : MulAction G ↑S] →
              {X : ↑S → V → Fin (m + 1) → ℝ} →
                {V0 : Set V} →
                  {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)} →
                    {D : PL.N2.CutData G X V0} → {ω N : ℕ} → PL.N2.HostSys ρ D ω N → Type :=
fun {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G ↑S]
    {X : ↑S → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
    {D : PL.N2.CutData G X V0} {ω N : ℕ} (H : PL.N2.HostSys ρ D ω N) ↦
  { a : V // a ∉ V0 } ⊕ G × (o : H.O) × (H.host o).U
```

Uses: [`PL.N2.HostSys`](#def-pl-n2-hostsys), [`PL.N2.fm`](#def-pl-n2-fm), [`PL.N2.CutData`](#def-pl-n2-cutdata), [`PL.N2.Hosts`](#def-pl-n2-hosts), [`PL.N2.IN`](#def-pl-n2-in), [`PL.N2.hv`](#def-pl-n2-hv), [`PL.N2.FN`](#def-pl-n2-fn).

<a id="def-pl-n2-vec"></a>
**`PL.N2.vec`** (line 98). The vertex vectors: `(X_y)_a`, and those of `R_{gv}[y] = g R_v[g⁻¹y]`.

```lean
def PL.N2.vec : {m n : ℕ} →
  {G V : Type} →
    [inst : Group G] →
      [inst_1 : MulAction G V] →
        [inst_2 : Fintype V] →
          {S : Set (Fin n → ℝ)} →
            [inst_3 : MulAction G ↑S] →
              {X : ↑S → V → Fin (m + 1) → ℝ} →
                {V0 : Set V} →
                  {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)} →
                    {D : PL.N2.CutData G X V0} →
                      {ω N : ℕ} → (H : PL.N2.HostSys ρ D ω N) → ↑S → PL.N2.Nm H → PT4Fin.Eh (m + 1) :=
fun {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G ↑S]
    {X : ↑S → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
    {D : PL.N2.CutData G X V0} {ω N : ℕ} (H : PL.N2.HostSys ρ D ω N) (y : ↑S) (x : PL.N2.Nm H) ↦
  match x with
  | Sum.inl a => PT4Fin.hom (X y) ↑a
  | Sum.inr q => (PL.N2.ac ↑(ρ q.1)) ((H.host q.2.fst).R (q.1⁻¹ • y) q.2.snd)
```

Uses: [`PL.N2.ac`](#def-pl-n2-ac), [`PL.N2.HostSys`](#def-pl-n2-hostsys), [`PL.N2.fm`](#def-pl-n2-fm), [`PL.N2.CutData`](#def-pl-n2-cutdata), [`PT4Fin.hom`](#def-pt4fin-hom), [`PL.N2.Hosts`](#def-pl-n2-hosts), [`PL.N2.Nm`](#def-pl-n2-nm), [`PL.N2.IN`](#def-pl-n2-in), [`PT4Fin.Eh`](#def-pt4fin-eh), [`PL.N2.hv`](#def-pl-n2-hv), [`PL.N2.FN`](#def-pl-n2-fn).

<a id="def-pl-n2-fq"></a>
**`PL.N2.FQ`** (line 103). The facet `q_k = 0` of the host at `g v`, `v = base o`.

```lean
def PL.N2.FQ : {m n : ℕ} →
  {G V : Type} →
    [inst : Group G] →
      [inst_1 : MulAction G V] →
        [inst_2 : Fintype V] →
          {S : Set (Fin n → ℝ)} →
            [inst_3 : MulAction G ↑S] →
              {X : ↑S → V → Fin (m + 1) → ℝ} →
                {V0 : Set V} →
                  {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)} →
                    {D : PL.N2.CutData G X V0} →
                      {ω N : ℕ} → (H : PL.N2.HostSys ρ D ω N) → G → (o : H.O) → (H.host o).K → Set (PL.N2.Nm H) :=
fun {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G ↑S]
    {X : ↑S → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
    {D : PL.N2.CutData G X V0} {ω N : ℕ} (H : PL.N2.HostSys ρ D ω N) (g : G) (o : H.O) (k : (H.host o).K) ↦
  {i : PL.N2.Nm H | ∃ (a : (H.host o).U), i = Sum.inr (g, ⟨o, a⟩) ∧ (H.host o).inc (Sum.inr k) a}
```

Uses: [`PL.N2.HostSys`](#def-pl-n2-hostsys), [`PL.N2.fm`](#def-pl-n2-fm), [`PL.N2.CutData`](#def-pl-n2-cutdata), [`PL.N2.Hosts`](#def-pl-n2-hosts), [`PL.N2.Nm`](#def-pl-n2-nm), [`PL.N2.IN`](#def-pl-n2-in), [`PL.N2.hv`](#def-pl-n2-hv), [`PL.N2.FN`](#def-pl-n2-fn).

<a id="def-pl-n2-fm-2"></a>
**`PL.N2.FM`** (line 106). The facet `M_p`: the vertices of `R_u[y]` on `p = 0` for each `u` with `p ∈ I_u`, and, if `p` is the form of the facet `Z` of `X_y`, the vertices in `Z` outside `V₀`.

```lean
def PL.N2.FM : {m n : ℕ} →
  {G V : Type} →
    [inst : Group G] →
      [inst_1 : MulAction G V] →
        [inst_2 : Fintype V] →
          {S : Set (Fin n → ℝ)} →
            [inst_3 : MulAction G ↑S] →
              {X : ↑S → V → Fin (m + 1) → ℝ} →
                {V0 : Set V} →
                  {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)} →
                    {D : PL.N2.CutData G X V0} →
                      {ω N : ℕ} → (H : PL.N2.HostSys ρ D ω N) → PL.N2.FN D → ↑S → Set (PL.N2.Nm H) :=
fun {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G ↑S]
    {X : ↑S → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
    {D : PL.N2.CutData G X V0} {ω N : ℕ} (H : PL.N2.HostSys ρ D ω N) (p : PL.N2.FN D) (y : ↑S) ↦
  {i : PL.N2.Nm H |
    match i with
    | Sum.inl a => ∃ (Z : Set V), p = Sum.inl Z ∧ ↑a ∈ Z
    | Sum.inr q => p ∈ PL.N2.IN D (q.1 • H.base q.2.fst) ∧ (PL.N2.fm ρ D p y) (PL.N2.vec H y (Sum.inr q)) = 0}
```

Uses: [`PL.N2.CutData`](#def-pl-n2-cutdata), [`PL.N2.HostSys`](#def-pl-n2-hostsys), [`PL.N2.fm`](#def-pl-n2-fm), [`PL.N2.Idx`](#def-pl-n2-idx), [`PL.N2.Hosts`](#def-pl-n2-hosts), [`PL.N2.turn`](#def-pl-n2-turn), [`PL.N2.Nm`](#def-pl-n2-nm), [`PL.N2.vec`](#def-pl-n2-vec), [`PL.N2.IN`](#def-pl-n2-in), [`PT4Fin.Eh`](#def-pt4fin-eh), [`PL.N2.hv`](#def-pl-n2-hv), [`PL.N2.FN`](#def-pl-n2-fn).

<a id="def-pl-n2-glued"></a>
**`PL.N2.Glued`** (line 111). THE GLUED POLYTOPES `P_y` of (eq:P): their vertices (up to positive factors the vectors `vec`) and the table of their facets, as it stands in Section "The polytopes"; the paper takes this table from [MF, Step 4.h].

```lean
structure PL.N2.Glued {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)}
  [MulAction G ↑S] {X : ↑S → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
  {D : PL.N2.CutData G X V0} {ω N : ℕ} [Fintype G] (H : PL.N2.HostSys ρ D ω N) : Type
number of parameters: 17
fields:
  PL.N2.Glued.P : ↑S → PL.N2.Nm H → Fin (m + 1) → ℝ
  PL.N2.Glued.P_vec : ∀ (y : ↑S) (i : PL.N2.Nm H), ∃ (c : ℝ), 0 < c ∧ PL.N2.vec H y i = c • PT4Fin.hom (self.P y) i
  PL.N2.Glued.poly : ∀ (y : ↑S), PU6.IsPolytope (self.P y)
  PL.N2.Glued.reg : ∀ (i : PL.N2.Nm H) (k : Fin (m + 1)),
      PT4.G.Reg Subtype.val fun (y : { x : Fin n → ℝ // x ∈ S }) ↦ self.P y i k
  PL.N2.Glued.facets : ∀ (y : ↑S) (F : Set (PL.N2.Nm H)),
      PT4Fin.IsFacet (self.P y) F ↔
        (∃ (g : G) (o : H.O) (k : (H.host o).K), F = PL.N2.FQ H g o k) ∨
          (∃ u ∈ V0, ∃ p ∈ PL.N2.IN D u, F = PL.N2.FM H p y) ∨
            ∃ (Z : Set V),
              PL.N2.Fc X Z ∧ Z ∩ V0 = ∅ ∧ F = {i : PL.N2.Nm H | ∃ (a : { a : V // a ∉ V0 }), i = Sum.inl a ∧ ↑a ∈ Z}
constructor:
  PL.N2.Glued.mk {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G ↑S]
    {X : ↑S → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)}
    {D : PL.N2.CutData G X V0} {ω N : ℕ} [Fintype G] {H : PL.N2.HostSys ρ D ω N} (P : ↑S → PL.N2.Nm H → Fin (m + 1) → ℝ)
    (P_vec : ∀ (y : ↑S) (i : PL.N2.Nm H), ∃ (c : ℝ), 0 < c ∧ PL.N2.vec H y i = c • PT4Fin.hom (P y) i)
    (poly : ∀ (y : ↑S), PU6.IsPolytope (P y))
    (reg : ∀ (i : PL.N2.Nm H) (k : Fin (m + 1)), PT4.G.Reg Subtype.val fun (y : { x : Fin n → ℝ // x ∈ S }) ↦ P y i k)
    (facets :
      ∀ (y : ↑S) (F : Set (PL.N2.Nm H)),
        PT4Fin.IsFacet (P y) F ↔
          (∃ (g : G) (o : H.O) (k : (H.host o).K), F = PL.N2.FQ H g o k) ∨
            (∃ u ∈ V0, ∃ p ∈ PL.N2.IN D u, F = PL.N2.FM H p y) ∨
              ∃ (Z : Set V),
                PL.N2.Fc X Z ∧
                  Z ∩ V0 = ∅ ∧ F = {i : PL.N2.Nm H | ∃ (a : { a : V // a ∉ V0 }), i = Sum.inl a ∧ ↑a ∈ Z}) :
    PL.N2.Glued H
```

Uses: [`PT4Fin.IsFacet`](#def-pt4fin-isfacet), [`PL.N2.Fc`](#def-pl-n2-fc), [`PL.N2.HostSys`](#def-pl-n2-hostsys), [`PL.N2.fm`](#def-pl-n2-fm), [`PL.N2.CutData`](#def-pl-n2-cutdata), [`PL.N2.FQ`](#def-pl-n2-fq), [`PT4Fin.hom`](#def-pt4fin-hom), [`PL.N2.Hosts`](#def-pl-n2-hosts), [`PL.N2.Nm`](#def-pl-n2-nm), [`PL.N2.vec`](#def-pl-n2-vec), [`PL.N2.FM`](#def-pl-n2-fm-2), [`PL.N2.IN`](#def-pl-n2-in), [`PT4Fin.Eh`](#def-pt4fin-eh), [`PL.N2.hv`](#def-pl-n2-hv), [`PT4.G.Reg`](#def-pt4-g-reg), [`PL.N2.FN`](#def-pl-n2-fn), [`PU6.IsPolytope`](#def-pu6-ispolytope).

### File `Library/NamelessSpaces/FactA.lean`

<a id="def-pl-n2-ex-cols"></a>
**`PL.N2.Ex.Cols`** (line 39). The `f ≥ 1` columns that are not integers.

```lean
structure PL.N2.Ex.Cols : Type
number of parameters: 0
fields:
  PL.N2.Ex.Cols.f : ℕ
  PL.N2.Ex.Cols.f1 : 1 ≤ self.f
  PL.N2.Ex.Cols.w : Fin self.f → ℝ
  PL.N2.Ex.Cols.wi : Function.Injective self.w
  PL.N2.Ex.Cols.L : ℕ
  PL.N2.Ex.Cols.wp : ∀ (i : Fin self.f),
      ∃ (p : ℕ), ↑p < self.w i ∧ self.w i < ↑p + 1 ∧ p < self.L ∧ (p % 12 = 3 ∨ p % 12 = 7)
constructor:
  PL.N2.Ex.Cols.mk (f : ℕ) (f1 : 1 ≤ f) (w : Fin f → ℝ) (wi : Function.Injective w) (L : ℕ)
    (wp : ∀ (i : Fin f), ∃ (p : ℕ), ↑p < w i ∧ w i < ↑p + 1 ∧ p < L ∧ (p % 12 = 3 ∨ p % 12 = 7)) : PL.N2.Ex.Cols
```

<a id="def-pl-n2-ex-cols-iscol"></a>
**`PL.N2.Ex.Cols.IsCol`** (line 52). `u` is a column for some `N_*`.

```lean
def PL.N2.Ex.Cols.IsCol : PL.N2.Ex.Cols → ℝ → Prop :=
fun (S : PL.N2.Ex.Cols) (u : ℝ) ↦ (∃ (k : ℕ), u = ↑k) ∨ ∃ (i : Fin S.f), u = S.w i
```

Uses: [`PL.N2.Ex.Cols`](#def-pl-n2-ex-cols).

<a id="def-pl-n2-ex-cols-ints"></a>
**`PL.N2.Ex.Cols.ints`** (line 55). The set of the integer columns `0, ..., N + 100`.

```lean
def PL.N2.Ex.Cols.ints : ℕ → Finset ℝ :=
fun (N : ℕ) ↦ Finset.image (fun (k : ℕ) ↦ ↑k) (Finset.range (N + 101))
```

<a id="def-pl-n2-ex-cols-nons"></a>
**`PL.N2.Ex.Cols.nons`** (line 57). The set of the columns that are not integers.

```lean
def PL.N2.Ex.Cols.nons : PL.N2.Ex.Cols → Finset ℝ :=
fun (S : PL.N2.Ex.Cols) ↦ Finset.image S.w Finset.univ
```

Uses: [`PL.N2.Ex.Cols`](#def-pl-n2-ex-cols).

<a id="def-pl-n2-ex-cols-xs"></a>
**`PL.N2.Ex.Cols.xs`** (line 73). The columns for `N_* = N` in their order: the integers `0, ..., N + 100` and the numbers `w i`.

```lean
def PL.N2.Ex.Cols.xs : (S : PL.N2.Ex.Cols) → (N : ℕ) → Fin (N + 101 + S.f) → ℝ :=
fun (S : PL.N2.Ex.Cols) (N : ℕ) ↦ ⇑((PL.N2.Ex.Cols.ints N ∪ S.nons).orderEmbOfFin (PL.N2.Ex.Cols.card S N))
```

Uses: [`PL.N2.Ex.Cols`](#def-pl-n2-ex-cols), [`PL.N2.Ex.Cols.nons`](#def-pl-n2-ex-cols-nons), [`PL.N2.Ex.Cols.ints`](#def-pl-n2-ex-cols-ints).

<a id="def-pl-n2-ex-cols-xe"></a>
**`PL.N2.Ex.Cols.xe`** (line 94). The columns as a function on `ℕ`, and their codes.

```lean
def PL.N2.Ex.Cols.xe : PL.N2.Ex.Cols → ℕ → ℕ → ℝ :=
fun (S : PL.N2.Ex.Cols) (N t : ℕ) ↦ if h : t < N + 101 + S.f then S.xs N ⟨t, h⟩ else 0
```

Uses: [`PL.N2.Ex.Cols`](#def-pl-n2-ex-cols), [`PL.N2.Ex.Cols.xs`](#def-pl-n2-ex-cols-xs).

<a id="def-pl-n2-ex-cols-c"></a>
**`PL.N2.Ex.Cols.C`** (line 97). The code `⌊x⌋ + ⌈x⌉` of the column with the number `t`.

```lean
def PL.N2.Ex.Cols.C : PL.N2.Ex.Cols → ℕ → ℕ → ℤ :=
fun (S : PL.N2.Ex.Cols) (N t : ℕ) ↦ ⌊S.xe N t⌋ + ⌈S.xe N t⌉
```

Uses: [`PL.N2.Ex.Cols`](#def-pl-n2-ex-cols), [`PL.N2.Ex.Cols.xe`](#def-pl-n2-ex-cols-xe).

<a id="def-pl-n2-ex-cl"></a>
**`PL.N2.Ex.cl`** (line 178). The cell `(u, z)` as a point.

```lean
def PL.N2.Ex.cl : ℝ → ℕ → PL.N2.Ex.Pl :=
fun (u : ℝ) (z : ℕ) ↦ ((u, u ^ 2), ↑z, ↑z ^ 2)
```

Uses: [`PL.N2.Ex.Pl`](#def-pl-n2-ex-pl).

<a id="def-pl-n2-ex-lk"></a>
**`PL.N2.Ex.lk`** (line 181). The linking cap `(x - m)² + (z - b₀)² - 4 + 3 s_i`.

```lean
def PL.N2.Ex.lk : {r : ℕ} → ℕ → ℕ → Fin r → PL.N2.Ex.Pt r →ᵃ[ℝ] ℝ :=
fun {r : ℕ} (m b0 : ℕ) (i : Fin r) ↦
  {
    toFun := fun (q : PL.N2.Ex.Pt r) ↦
      (PL.N2.Ex.af 1 (-(2 * ↑m)) 1 (-(2 * ↑b0)) (↑m ^ 2 + ↑b0 ^ 2 - 4)) q.1 + 3 * q.2 i,
    linear :=
      (PL.N2.Ex.af 1 (-(2 * ↑m)) 1 (-(2 * ↑b0)) (↑m ^ 2 + ↑b0 ^ 2 - 4)).linear ∘ₗ
          LinearMap.fst ℝ PL.N2.Ex.Pl (Fin r → ℝ) +
        3 • LinearMap.proj i ∘ₗ LinearMap.snd ℝ PL.N2.Ex.Pl (Fin r → ℝ),
    map_vadd' := PL.N2.Ex.lk._proof_7 m b0 i }
```

Uses: [`PL.N2.Ex.af`](#def-pl-n2-ex-af), [`PL.N2.Ex.Pl`](#def-pl-n2-ex-pl), [`PL.N2.Ex.Pt`](#def-pl-n2-ex-pt).

<a id="def-pl-n2-ex-src"></a>
**`PL.N2.Ex.Src`** (line 194). THE DATA OF THE LARGE HOSTS THAT DO NOT DEPEND ON `N_*`, with the properties that the text before Lemma `lem:facts` recalls from [MF, Appendix A].

```lean
structure PL.N2.Ex.Src (r : ℕ) : Type 1
number of parameters: 1
parents:
  PL.N2.Ex.Src.toCols : PL.N2.Ex.Cols
fields:
  PL.N2.Ex.Cols.f : ℕ
  PL.N2.Ex.Cols.f1 : 1 ≤ self.f
  PL.N2.Ex.Cols.w : Fin self.f → ℝ
  PL.N2.Ex.Cols.wi : Function.Injective self.w
  PL.N2.Ex.Cols.L : ℕ
  PL.N2.Ex.Cols.wp : ∀ (i : Fin self.f),
      ∃ (p : ℕ), ↑p < self.w i ∧ self.w i < ↑p + 1 ∧ p < self.L ∧ (p % 12 = 3 ∨ p % 12 = 7)
  PL.N2.Ex.Src.H' : ℕ
  PL.N2.Ex.Src.k0 : ℕ
  PL.N2.Ex.Src.b0 : ℕ
  PL.N2.Ex.Src.hk : self.H' + 20 * r + 20 + 10 < self.k0
  PL.N2.Ex.Src.hb : self.H' + 20 * r + 20 < self.b0
  PL.N2.Ex.Src.hL : self.k0 + (self.H' + 20 * r + 20) ≤ self.L ∧ self.b0 + (self.H' + 20 * r + 20) ≤ self.L
  PL.N2.Ex.Src.KA : Type
  PL.N2.Ex.Src.fKA : Fintype self.KA
  PL.N2.Ex.Src.capA : self.KA → PL.N2.Ex.Pl →ᵃ[ℝ] ℝ
  PL.N2.Ex.Src.A1 : ∀ (k : self.KA) (u : ℝ) (z : ℕ),
      self.IsCol u → (self.capA k) (PL.N2.Ex.cl u z) ≤ 0 → 10 ≤ u ∧ u ≤ ↑self.L ∧ 2 ≤ z ∧ z ≤ self.L
  PL.N2.Ex.Src.A2 : ∀ (k : self.KA) (u : ℝ) (z : ℕ),
      self.IsCol u →
        |u - ↑self.k0| ≤ ↑(self.H' + 20 * r + 20) →
          |↑z - ↑self.b0| ≤ ↑(self.H' + 20 * r + 20) → 0 < (self.capA k) (PL.N2.Ex.cl u z)
  PL.N2.Ex.Src.A3 : ∀ (k k' : self.KA) (u : ℝ) (z : ℕ),
      self.IsCol u → k ≠ k' → (self.capA k) (PL.N2.Ex.cl u z) < 0 → 0 < (self.capA k') (PL.N2.Ex.cl u z)
  PL.N2.Ex.Src.A4 : ∀ (k k' : self.KA) (u u' : ℝ) (z : ℕ),
      self.IsCol u →
        self.IsCol u' →
          u < u' →
            (∀ (v : ℝ), self.IsCol v → ¬(u < v ∧ v < u')) →
              k ≠ k' → (self.capA k) (PL.N2.Ex.cl u z) < 0 → ¬(self.capA k') (PL.N2.Ex.cl u' z) < 0
  PL.N2.Ex.Src.A5 : ∀ (k k' : self.KA) (u : ℝ) (z : ℕ),
      self.IsCol u → k ≠ k' → (self.capA k) (PL.N2.Ex.cl u z) < 0 → ¬(self.capA k') (PL.N2.Ex.cl u (z + 1)) < 0
  PL.N2.Ex.Src.KU : Type
  PL.N2.Ex.Src.fKU : Fintype self.KU
  PL.N2.Ex.Src.capU : self.KU → PL.N2.Ex.Pt r →ᵃ[ℝ] ℝ
  PL.N2.Ex.Src.U1 : ∀ (N : ℕ),
      self.L + 10 ≤ N →
        ∀ (k : self.KU) (q : PL.N2.Ex.Pt r),
          q.1.1 ∈ PL.N2.Ex.Pg (self.xs N) →
            (q.1.2 ∈ PL.N2.Ex.Pg fun (j : Fin (N + 101)) ↦ ↑↑j) →
              (∀ (i : Fin r), 0 ≤ q.2 i ∧ q.2 i ≤ 1) →
                (self.capU k) q ≤ 0 →
                  q.1.1.2 - 2 * ↑self.k0 * q.1.1.1 + ↑self.k0 ^ 2 - ↑self.H' ^ 2 ≤ 0 ∧
                    q.1.2.2 - 2 * ↑self.b0 * q.1.2.1 + ↑self.b0 ^ 2 - ↑self.H' ^ 2 ≤ 0
  PL.N2.Ex.Src.jj : Fin r × Bool → ℕ
  PL.N2.Ex.Src.jinj : Function.Injective self.jj
  PL.N2.Ex.Src.j1 : ∀ (c : Fin r × Bool), 1 ≤ self.jj c ∧ self.jj c ≤ 2 * r
constructor:
  PL.N2.Ex.Src.mk {r : ℕ} (toCols : PL.N2.Ex.Cols) (H' k0 b0 : ℕ) (hk : H' + 20 * r + 20 + 10 < k0)
    (hb : H' + 20 * r + 20 < b0) (hL : k0 + (H' + 20 * r + 20) ≤ toCols.L ∧ b0 + (H' + 20 * r + 20) ≤ toCols.L)
    (KA : Type) [fKA : Fintype KA] (capA : KA → PL.N2.Ex.Pl →ᵃ[ℝ] ℝ)
    (A1 :
      ∀ (k : KA) (u : ℝ) (z : ℕ),
        toCols.IsCol u → (capA k) (PL.N2.Ex.cl u z) ≤ 0 → 10 ≤ u ∧ u ≤ ↑toCols.L ∧ 2 ≤ z ∧ z ≤ toCols.L)
    (A2 :
      ∀ (k : KA) (u : ℝ) (z : ℕ),
        toCols.IsCol u →
          |u - ↑k0| ≤ ↑(H' + 20 * r + 20) → |↑z - ↑b0| ≤ ↑(H' + 20 * r + 20) → 0 < (capA k) (PL.N2.Ex.cl u z))
    (A3 :
      ∀ (k k' : KA) (u : ℝ) (z : ℕ),
        toCols.IsCol u → k ≠ k' → (capA k) (PL.N2.Ex.cl u z) < 0 → 0 < (capA k') (PL.N2.Ex.cl u z))
    (A4 :
      ∀ (k k' : KA) (u u' : ℝ) (z : ℕ),
        toCols.IsCol u →
          toCols.IsCol u' →
            u < u' →
              (∀ (v : ℝ), toCols.IsCol v → ¬(u < v ∧ v < u')) →
                k ≠ k' → (capA k) (PL.N2.Ex.cl u z) < 0 → ¬(capA k') (PL.N2.Ex.cl u' z) < 0)
    (A5 :
      ∀ (k k' : KA) (u : ℝ) (z : ℕ),
        toCols.IsCol u → k ≠ k' → (capA k) (PL.N2.Ex.cl u z) < 0 → ¬(capA k') (PL.N2.Ex.cl u (z + 1)) < 0)
    (KU : Type) [fKU : Fintype KU] (capU : KU → PL.N2.Ex.Pt r →ᵃ[ℝ] ℝ)
    (U1 :
      ∀ (N : ℕ),
        toCols.L + 10 ≤ N →
          ∀ (k : KU) (q : PL.N2.Ex.Pt r),
            q.1.1 ∈ PL.N2.Ex.Pg (toCols.xs N) →
              (q.1.2 ∈ PL.N2.Ex.Pg fun (j : Fin (N + 101)) ↦ ↑↑j) →
                (∀ (i : Fin r), 0 ≤ q.2 i ∧ q.2 i ≤ 1) →
                  (capU k) q ≤ 0 →
                    q.1.1.2 - 2 * ↑k0 * q.1.1.1 + ↑k0 ^ 2 - ↑H' ^ 2 ≤ 0 ∧
                      q.1.2.2 - 2 * ↑b0 * q.1.2.1 + ↑b0 ^ 2 - ↑H' ^ 2 ≤ 0)
    (jj : Fin r × Bool → ℕ) (jinj : Function.Injective jj) (j1 : ∀ (c : Fin r × Bool), 1 ≤ jj c ∧ jj c ≤ 2 * r) :
    PL.N2.Ex.Src r
field notation resolution order:
  PL.N2.Ex.Src, PL.N2.Ex.Cols
```

Uses: [`PL.N2.Ex.Cols.IsCol`](#def-pl-n2-ex-cols-iscol), [`PL.N2.Ex.Cols`](#def-pl-n2-ex-cols), [`PL.N2.Ex.cl`](#def-pl-n2-ex-cl), [`PL.N2.Ex.Pg`](#def-pl-n2-ex-pg), [`PL.N2.Ex.Pl`](#def-pl-n2-ex-pl), [`PL.N2.Ex.Cols.xs`](#def-pl-n2-ex-cols-xs), [`PL.N2.Ex.Pt`](#def-pl-n2-ex-pt).

<a id="def-pl-n2-ex-src-instfintypeka"></a>
**`PL.N2.Ex.Src.instFintypeKA`** (line 227). The set of the names of the arithmetic caps is finite.

```lean
@[instance_reducible] def PL.N2.Ex.Src.instFintypeKA : {r : ℕ} → (S : PL.N2.Ex.Src r) → Fintype S.KA :=
fun {r : ℕ} (S : PL.N2.Ex.Src r) ↦ S.fKA
```

Uses: [`PL.N2.Ex.Src`](#def-pl-n2-ex-src).

<a id="def-pl-n2-ex-src-instfintypeku"></a>
**`PL.N2.Ex.Src.instFintypeKU`** (line 229). The set of the names of the linking and level caps is finite.

```lean
@[instance_reducible] def PL.N2.Ex.Src.instFintypeKU : {r : ℕ} → (S : PL.N2.Ex.Src r) → Fintype S.KU :=
fun {r : ℕ} (S : PL.N2.Ex.Src r) ↦ S.fKU
```

Uses: [`PL.N2.Ex.Src`](#def-pl-n2-ex-src).

<a id="def-pl-n2-ex-src-ctr"></a>
**`PL.N2.Ex.Src.ctr`** (line 233). The centre `k₀ + H' + 10 j` of a linking cap.

```lean
def PL.N2.Ex.Src.ctr : {r : ℕ} → PL.N2.Ex.Src r → Fin r × Bool → ℕ :=
fun {r : ℕ} (S : PL.N2.Ex.Src r) (c : Fin r × Bool) ↦ S.k0 + S.H' + 10 * S.jj c
```

Uses: [`PL.N2.Ex.Src`](#def-pl-n2-ex-src).

<a id="def-pl-n2-ex-src-host"></a>
**`PL.N2.Ex.Src.host`** (line 235). THE LARGE HOST for `N_* = N`.

```lean
def PL.N2.Ex.Src.host : {r : ℕ} → (S : PL.N2.Ex.Src r) → (N : ℕ) → S.L + 10 ≤ N → PL.N2.Ex.Host r :=
fun {r : ℕ} (S : PL.N2.Ex.Src r) (N : ℕ) (hN : S.L + 10 ≤ N) ↦
  { N := N, f := S.f, f1 := PL.N2.Ex.Src.host._proof_2 S, xs := S.xs N, mono := PL.N2.Ex.Src.host._proof_3 S N,
    int := PL.N2.Ex.Src.host._proof_4 S N, non := PL.N2.Ex.Src.host._proof_6 S N hN, Kn := S.KA ⊕ PL.N2.Ex.Fr N S.f,
    fKn := instFintypeSum S.KA (PL.N2.Ex.Fr N S.f), Ku := S.KU ⊕ Fin r × Bool,
    fKu := instFintypeSum S.KU (Fin r × Bool), capn := Sum.elim S.capA (PL.N2.Ex.fcap (S.xe N) (S.C N)),
    capu := Sum.elim S.capU fun (c : Fin r × Bool) ↦ PL.N2.Ex.lk (S.ctr c) S.b0 c.1 }
```

Uses: [`PL.N2.Ex.Src`](#def-pl-n2-ex-src), [`PL.N2.Ex.Cols.C`](#def-pl-n2-ex-cols-c), [`PL.N2.Ex.Fr`](#def-pl-n2-ex-fr), [`PL.N2.Ex.Cols`](#def-pl-n2-ex-cols), [`PL.N2.Ex.Src.ctr`](#def-pl-n2-ex-src-ctr), [`PL.N2.Ex.instFintypeFr`](#def-pl-n2-ex-instfintypefr), [`PL.N2.Ex.Src.instFintypeKU`](#def-pl-n2-ex-src-instfintypeku), [`PL.N2.Ex.Host`](#def-pl-n2-ex-host), [`PL.N2.Ex.fcap`](#def-pl-n2-ex-fcap), [`PL.N2.Ex.Cols.xe`](#def-pl-n2-ex-cols-xe), [`PL.N2.Ex.Src.instFintypeKA`](#def-pl-n2-ex-src-instfintypeka), [`PL.N2.Ex.Pl`](#def-pl-n2-ex-pl), [`PL.N2.Ex.Cols.xs`](#def-pl-n2-ex-cols-xs), [`PL.N2.Ex.Pt`](#def-pl-n2-ex-pt), [`PL.N2.Ex.lk`](#def-pl-n2-ex-lk).

### File `Library/NamelessSpaces/FactFrame.lean`

<a id="def-pl-n2-ex-fr-proxytypeequiv"></a>
**`PL.N2.Ex.Fr.proxyTypeEquiv`** (line None). An equivalence between the "proxy type" `PL.N2.Ex.Fr.proxyType` and `PL.N2.Ex.Fr`.

```lean
protected def PL.N2.Ex.Fr.proxyTypeEquiv : (N f : ℕ) →
  (_ : Fin (N + 99)) × Fin 3 ⊕
      Fin (N + 98) ⊕ Fin (N + 97) ⊕ (_ : Fin (N + 99 + f)) × Fin 3 ⊕ Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3 ≃
    PL.N2.Ex.Fr N f :=
fun (N f : ℕ) ↦
  {
    toFun :=
      fun
        (x :
          (_ : Fin (N + 99)) × Fin 3 ⊕
            Fin (N + 98) ⊕ Fin (N + 97) ⊕ (_ : Fin (N + 99 + f)) × Fin 3 ⊕ Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
      match x with
      | Sum.inl ⟨a, a_1⟩ => PL.N2.Ex.Fr.a a a_1
      | Sum.inr (Sum.inl a) => PL.N2.Ex.Fr.b a
      | Sum.inr (Sum.inr (Sum.inl a)) => PL.N2.Ex.Fr.c a
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩))) => PL.N2.Ex.Fr.d a a_1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) => PL.N2.Ex.Fr.e a
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))) => PL.N2.Ex.Fr.g a
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))) => PL.N2.Ex.Fr.l a,
    invFun := fun (x : PL.N2.Ex.Fr N f) ↦
      match x with
      | PL.N2.Ex.Fr.a a a_1 => Sum.inl ⟨a, a_1⟩
      | PL.N2.Ex.Fr.b a => Sum.inr (Sum.inl a)
      | PL.N2.Ex.Fr.c a => Sum.inr (Sum.inr (Sum.inl a))
      | PL.N2.Ex.Fr.d a a_1 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩)))
      | PL.N2.Ex.Fr.e a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
      | PL.N2.Ex.Fr.g a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
      | PL.N2.Ex.Fr.l a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))),
    left_inv :=
      fun
        (x :
          (_ : Fin (N + 99)) × Fin 3 ⊕
            Fin (N + 98) ⊕ Fin (N + 97) ⊕ (_ : Fin (N + 99 + f)) × Fin 3 ⊕ Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
      Sum.casesOn (motive :=
        fun
          (t :
            (_ : Fin (N + 99)) × Fin 3 ⊕
              Fin (N + 98) ⊕ Fin (N + 97) ⊕ (_ : Fin (N + 99 + f)) × Fin 3 ⊕ Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
        x = t →
          (fun (x : PL.N2.Ex.Fr N f) ↦
                match x with
                | PL.N2.Ex.Fr.a a a_1 => Sum.inl ⟨a, a_1⟩
                | PL.N2.Ex.Fr.b a => Sum.inr (Sum.inl a)
                | PL.N2.Ex.Fr.c a => Sum.inr (Sum.inr (Sum.inl a))
                | PL.N2.Ex.Fr.d a a_1 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩)))
                | PL.N2.Ex.Fr.e a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
                | PL.N2.Ex.Fr.g a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
                | PL.N2.Ex.Fr.l a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))))
              ((fun
                    (x :
                      (_ : Fin (N + 99)) × Fin 3 ⊕
                        Fin (N + 98) ⊕
                          Fin (N + 97) ⊕ (_ : Fin (N + 99 + f)) × Fin 3 ⊕ Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
                  match x with
                  | Sum.inl ⟨a, a_1⟩ => PL.N2.Ex.Fr.a a a_1
                  | Sum.inr (Sum.inl a) => PL.N2.Ex.Fr.b a
                  | Sum.inr (Sum.inr (Sum.inl a)) => PL.N2.Ex.Fr.c a
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩))) => PL.N2.Ex.Fr.d a a_1
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) => PL.N2.Ex.Fr.e a
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))) => PL.N2.Ex.Fr.g a
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))) => PL.N2.Ex.Fr.l a)
                x) =
            x)
        x
        (fun (val : (_ : Fin (N + 99)) × Fin 3) (h : x = Sum.inl val) ↦
          Eq.symm h ▸
            Eq.refl
              ((fun (x : PL.N2.Ex.Fr N f) ↦
                  match x with
                  | PL.N2.Ex.Fr.a a a_1 => Sum.inl ⟨a, a_1⟩
                  | PL.N2.Ex.Fr.b a => Sum.inr (Sum.inl a)
                  | PL.N2.Ex.Fr.c a => Sum.inr (Sum.inr (Sum.inl a))
                  | PL.N2.Ex.Fr.d a a_1 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩)))
                  | PL.N2.Ex.Fr.e a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
                  | PL.N2.Ex.Fr.g a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
                  | PL.N2.Ex.Fr.l a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))))
                ((fun
                      (x :
                        (_ : Fin (N + 99)) × Fin 3 ⊕
                          Fin (N + 98) ⊕
                            Fin (N + 97) ⊕ (_ : Fin (N + 99 + f)) × Fin 3 ⊕ Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
                    match x with
                    | Sum.inl ⟨a, a_1⟩ => PL.N2.Ex.Fr.a a a_1
                    | Sum.inr (Sum.inl a) => PL.N2.Ex.Fr.b a
                    | Sum.inr (Sum.inr (Sum.inl a)) => PL.N2.Ex.Fr.c a
                    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩))) => PL.N2.Ex.Fr.d a a_1
                    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) => PL.N2.Ex.Fr.e a
                    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))) => PL.N2.Ex.Fr.g a
                    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))) => PL.N2.Ex.Fr.l a)
                  (Sum.inl val))))
        (fun (x_1 : Fin (N + 98) ⊕ Fin (N + 97) ⊕ (_ : Fin (N + 99 + f)) × Fin 3 ⊕ Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3)
            (h : x = Sum.inr x_1) ↦
          Eq.symm h ▸
            Sum.casesOn (motive :=
              fun
                (t :
                  Fin (N + 98) ⊕ Fin (N + 97) ⊕ (_ : Fin (N + 99 + f)) × Fin 3 ⊕ Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
              x_1 = t →
                (fun (x : PL.N2.Ex.Fr N f) ↦
                      match x with
                      | PL.N2.Ex.Fr.a a a_1 => Sum.inl ⟨a, a_1⟩
                      | PL.N2.Ex.Fr.b a => Sum.inr (Sum.inl a)
                      | PL.N2.Ex.Fr.c a => Sum.inr (Sum.inr (Sum.inl a))
                      | PL.N2.Ex.Fr.d a a_1 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩)))
                      | PL.N2.Ex.Fr.e a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
                      | PL.N2.Ex.Fr.g a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
                      | PL.N2.Ex.Fr.l a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))))
                    ((fun
                          (x :
                            (_ : Fin (N + 99)) × Fin 3 ⊕
                              Fin (N + 98) ⊕
                                Fin (N + 97) ⊕ (_ : Fin (N + 99 + f)) × Fin 3 ⊕ Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
                        match x with
                        | Sum.inl ⟨a, a_1⟩ => PL.N2.Ex.Fr.a a a_1
                        | Sum.inr (Sum.inl a) => PL.N2.Ex.Fr.b a
                        | Sum.inr (Sum.inr (Sum.inl a)) => PL.N2.Ex.Fr.c a
                        | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩))) => PL.N2.Ex.Fr.d a a_1
                        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) => PL.N2.Ex.Fr.e a
                        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))) => PL.N2.Ex.Fr.g a
                        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))) => PL.N2.Ex.Fr.l a)
                      (Sum.inr x_1)) =
                  Sum.inr x_1)
              x_1
              (fun (val : Fin (N + 98)) (h : x_1 = Sum.inl val) ↦
                Eq.symm h ▸
                  Eq.refl
                    ((fun (x : PL.N2.Ex.Fr N f) ↦
                        match x with
                        | PL.N2.Ex.Fr.a a a_1 => Sum.inl ⟨a, a_1⟩
                        | PL.N2.Ex.Fr.b a => Sum.inr (Sum.inl a)
                        | PL.N2.Ex.Fr.c a => Sum.inr (Sum.inr (Sum.inl a))
                        | PL.N2.Ex.Fr.d a a_1 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩)))
                        | PL.N2.Ex.Fr.e a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
                        | PL.N2.Ex.Fr.g a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
                        | PL.N2.Ex.Fr.l a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))))
                      ((fun
                            (x :
                              (_ : Fin (N + 99)) × Fin 3 ⊕
                                Fin (N + 98) ⊕
                                  Fin (N + 97) ⊕ (_ : Fin (N + 99 + f)) × Fin 3 ⊕ Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
                          match x with
                          | Sum.inl ⟨a, a_1⟩ => PL.N2.Ex.Fr.a a a_1
                          | Sum.inr (Sum.inl a) => PL.N2.Ex.Fr.b a
                          | Sum.inr (Sum.inr (Sum.inl a)) => PL.N2.Ex.Fr.c a
                          | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩))) => PL.N2.Ex.Fr.d a a_1
                          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) => PL.N2.Ex.Fr.e a
                          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))) => PL.N2.Ex.Fr.g a
                          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))) => PL.N2.Ex.Fr.l a)
                        (Sum.inr (Sum.inl val)))))
              (fun (x : Fin (N + 97) ⊕ (_ : Fin (N + 99 + f)) × Fin 3 ⊕ Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3)
                  (h : x_1 = Sum.inr x) ↦
                Eq.symm h ▸
                  Sum.casesOn (motive :=
                    fun (t : Fin (N + 97) ⊕ (_ : Fin (N + 99 + f)) × Fin 3 ⊕ Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
                    x = t →
                      (fun (x : PL.N2.Ex.Fr N f) ↦
                            match x with
                            | PL.N2.Ex.Fr.a a a_1 => Sum.inl ⟨a, a_1⟩
                            | PL.N2.Ex.Fr.b a => Sum.inr (Sum.inl a)
                            | PL.N2.Ex.Fr.c a => Sum.inr (Sum.inr (Sum.inl a))
                            | PL.N2.Ex.Fr.d a a_1 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩)))
                            | PL.N2.Ex.Fr.e a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
                            | PL.N2.Ex.Fr.g a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
                            | PL.N2.Ex.Fr.l a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))))
                          ((fun
                                (x :
                                  (_ : Fin (N + 99)) × Fin 3 ⊕
                                    Fin (N + 98) ⊕
                                      Fin (N + 97) ⊕
                                        (_ : Fin (N + 99 + f)) × Fin 3 ⊕ Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
                              match x with
                              | Sum.inl ⟨a, a_1⟩ => PL.N2.Ex.Fr.a a a_1
                              | Sum.inr (Sum.inl a) => PL.N2.Ex.Fr.b a
                              | Sum.inr (Sum.inr (Sum.inl a)) => PL.N2.Ex.Fr.c a
                              | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩))) => PL.N2.Ex.Fr.d a a_1
                              | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) => PL.N2.Ex.Fr.e a
                              | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))) => PL.N2.Ex.Fr.g a
                              | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))) => PL.N2.Ex.Fr.l a)
                            (Sum.inr (Sum.inr x))) =
                        Sum.inr (Sum.inr x))
                    x
                    (fun (val : Fin (N + 97)) (h : x = Sum.inl val) ↦
                      Eq.symm h ▸
                        Eq.refl
                          ((fun (x : PL.N2.Ex.Fr N f) ↦
                              match x with
                              | PL.N2.Ex.Fr.a a a_1 => Sum.inl ⟨a, a_1⟩
                              | PL.N2.Ex.Fr.b a => Sum.inr (Sum.inl a)
                              | PL.N2.Ex.Fr.c a => Sum.inr (Sum.inr (Sum.inl a))
                              | PL.N2.Ex.Fr.d a a_1 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩)))
                              | PL.N2.Ex.Fr.e a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
                              | PL.N2.Ex.Fr.g a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
                              | PL.N2.Ex.Fr.l a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))))
                            ((fun
                                  (x :
                                    (_ : Fin (N + 99)) × Fin 3 ⊕
                                      Fin (N + 98) ⊕
                                        Fin (N + 97) ⊕
                                          (_ : Fin (N + 99 + f)) × Fin 3 ⊕ Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
                                match x with
                                | Sum.inl ⟨a, a_1⟩ => PL.N2.Ex.Fr.a a a_1
                                | Sum.inr (Sum.inl a) => PL.N2.Ex.Fr.b a
                                | Sum.inr (Sum.inr (Sum.inl a)) => PL.N2.Ex.Fr.c a
                                | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩))) => PL.N2.Ex.Fr.d a a_1
                                | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) => PL.N2.Ex.Fr.e a
                                | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))) => PL.N2.Ex.Fr.g a
                                | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))) => PL.N2.Ex.Fr.l a)
                              (Sum.inr (Sum.inr (Sum.inl val))))))
                    (fun (x_2 : (_ : Fin (N + 99 + f)) × Fin 3 ⊕ Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3)
                        (h : x = Sum.inr x_2) ↦
                      Eq.symm h ▸
                        Sum.casesOn (motive :=
                          fun (t : (_ : Fin (N + 99 + f)) × Fin 3 ⊕ Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
                          x_2 = t →
                            (fun (x : PL.N2.Ex.Fr N f) ↦
                                  match x with
                                  | PL.N2.Ex.Fr.a a a_1 => Sum.inl ⟨a, a_1⟩
                                  | PL.N2.Ex.Fr.b a => Sum.inr (Sum.inl a)
                                  | PL.N2.Ex.Fr.c a => Sum.inr (Sum.inr (Sum.inl a))
                                  | PL.N2.Ex.Fr.d a a_1 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩)))
                                  | PL.N2.Ex.Fr.e a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
                                  | PL.N2.Ex.Fr.g a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
                                  | PL.N2.Ex.Fr.l a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))))
                                ((fun
                                      (x :
                                        (_ : Fin (N + 99)) × Fin 3 ⊕
                                          Fin (N + 98) ⊕
                                            Fin (N + 97) ⊕
                                              (_ : Fin (N + 99 + f)) × Fin 3 ⊕ Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
                                    match x with
                                    | Sum.inl ⟨a, a_1⟩ => PL.N2.Ex.Fr.a a a_1
                                    | Sum.inr (Sum.inl a) => PL.N2.Ex.Fr.b a
                                    | Sum.inr (Sum.inr (Sum.inl a)) => PL.N2.Ex.Fr.c a
                                    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩))) => PL.N2.Ex.Fr.d a a_1
                                    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) => PL.N2.Ex.Fr.e a
                                    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))) => PL.N2.Ex.Fr.g a
                                    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))) => PL.N2.Ex.Fr.l a)
                                  (Sum.inr (Sum.inr (Sum.inr x_2)))) =
                              Sum.inr (Sum.inr (Sum.inr x_2)))
                          x_2
                          (fun (val : (_ : Fin (N + 99 + f)) × Fin 3) (h : x_2 = Sum.inl val) ↦
                            Eq.symm h ▸
                              Eq.refl
                                ((fun (x : PL.N2.Ex.Fr N f) ↦
                                    match x with
                                    | PL.N2.Ex.Fr.a a a_1 => Sum.inl ⟨a, a_1⟩
                                    | PL.N2.Ex.Fr.b a => Sum.inr (Sum.inl a)
                                    | PL.N2.Ex.Fr.c a => Sum.inr (Sum.inr (Sum.inl a))
                                    | PL.N2.Ex.Fr.d a a_1 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩)))
                                    | PL.N2.Ex.Fr.e a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
                                    | PL.N2.Ex.Fr.g a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
                                    | PL.N2.Ex.Fr.l a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))))
                                  ((fun
                                        (x :
                                          (_ : Fin (N + 99)) × Fin 3 ⊕
                                            Fin (N + 98) ⊕
                                              Fin (N + 97) ⊕
                                                (_ : Fin (N + 99 + f)) × Fin 3 ⊕ Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
                                      match x with
                                      | Sum.inl ⟨a, a_1⟩ => PL.N2.Ex.Fr.a a a_1
                                      | Sum.inr (Sum.inl a) => PL.N2.Ex.Fr.b a
                                      | Sum.inr (Sum.inr (Sum.inl a)) => PL.N2.Ex.Fr.c a
                                      | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩))) => PL.N2.Ex.Fr.d a a_1
                                      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) => PL.N2.Ex.Fr.e a
                                      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))) => PL.N2.Ex.Fr.g a
                                      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))) => PL.N2.Ex.Fr.l a)
                                    (Sum.inr (Sum.inr (Sum.inr (Sum.inl val)))))))
                          (fun (x : Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) (h : x_2 = Sum.inr x) ↦
                            Eq.symm h ▸
                              Sum.casesOn (motive := fun (t : Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
                                x = t →
                                  (fun (x : PL.N2.Ex.Fr N f) ↦
                                        match x with
                                        | PL.N2.Ex.Fr.a a a_1 => Sum.inl ⟨a, a_1⟩
                                        | PL.N2.Ex.Fr.b a => Sum.inr (Sum.inl a)
                                        | PL.N2.Ex.Fr.c a => Sum.inr (Sum.inr (Sum.inl a))
                                        | PL.N2.Ex.Fr.d a a_1 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩)))
                                        | PL.N2.Ex.Fr.e a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
                                        | PL.N2.Ex.Fr.g a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
                                        | PL.N2.Ex.Fr.l a =>
                                          Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))))
                                      ((fun
                                            (x :
                                              (_ : Fin (N + 99)) × Fin 3 ⊕
                                                Fin (N + 98) ⊕
                                                  Fin (N + 97) ⊕
                                                    (_ : Fin (N + 99 + f)) × Fin 3 ⊕
                                                      Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
                                          match x with
                                          | Sum.inl ⟨a, a_1⟩ => PL.N2.Ex.Fr.a a a_1
                                          | Sum.inr (Sum.inl a) => PL.N2.Ex.Fr.b a
                                          | Sum.inr (Sum.inr (Sum.inl a)) => PL.N2.Ex.Fr.c a
                                          | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩))) => PL.N2.Ex.Fr.d a a_1
                                          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) => PL.N2.Ex.Fr.e a
                                          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))) =>
                                            PL.N2.Ex.Fr.g a
                                          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))) =>
                                            PL.N2.Ex.Fr.l a)
                                        (Sum.inr (Sum.inr (Sum.inr (Sum.inr x))))) =
                                    Sum.inr (Sum.inr (Sum.inr (Sum.inr x))))
                                x
                                (fun (val : Fin (N + 98)) (h : x = Sum.inl val) ↦
                                  Eq.symm h ▸
                                    Eq.refl
                                      ((fun (x : PL.N2.Ex.Fr N f) ↦
                                          match x with
                                          | PL.N2.Ex.Fr.a a a_1 => Sum.inl ⟨a, a_1⟩
                                          | PL.N2.Ex.Fr.b a => Sum.inr (Sum.inl a)
                                          | PL.N2.Ex.Fr.c a => Sum.inr (Sum.inr (Sum.inl a))
                                          | PL.N2.Ex.Fr.d a a_1 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩)))
                                          | PL.N2.Ex.Fr.e a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
                                          | PL.N2.Ex.Fr.g a =>
                                            Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
                                          | PL.N2.Ex.Fr.l a =>
                                            Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))))
                                        ((fun
                                              (x :
                                                (_ : Fin (N + 99)) × Fin 3 ⊕
                                                  Fin (N + 98) ⊕
                                                    Fin (N + 97) ⊕
                                                      (_ : Fin (N + 99 + f)) × Fin 3 ⊕
                                                        Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
                                            match x with
                                            | Sum.inl ⟨a, a_1⟩ => PL.N2.Ex.Fr.a a a_1
                                            | Sum.inr (Sum.inl a) => PL.N2.Ex.Fr.b a
                                            | Sum.inr (Sum.inr (Sum.inl a)) => PL.N2.Ex.Fr.c a
                                            | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩))) => PL.N2.Ex.Fr.d a a_1
                                            | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) => PL.N2.Ex.Fr.e a
                                            | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))) =>
                                              PL.N2.Ex.Fr.g a
                                            | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))) =>
                                              PL.N2.Ex.Fr.l a)
                                          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl val))))))))
                                (fun (x_3 : Fin (N + 97) ⊕ Fin 3) (h : x = Sum.inr x_3) ↦
                                  Eq.symm h ▸
                                    Sum.casesOn (motive := fun (t : Fin (N + 97) ⊕ Fin 3) ↦
                                      x_3 = t →
                                        (fun (x : PL.N2.Ex.Fr N f) ↦
                                              match x with
                                              | PL.N2.Ex.Fr.a a a_1 => Sum.inl ⟨a, a_1⟩
                                              | PL.N2.Ex.Fr.b a => Sum.inr (Sum.inl a)
                                              | PL.N2.Ex.Fr.c a => Sum.inr (Sum.inr (Sum.inl a))
                                              | PL.N2.Ex.Fr.d a a_1 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩)))
                                              | PL.N2.Ex.Fr.e a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
                                              | PL.N2.Ex.Fr.g a =>
                                                Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
                                              | PL.N2.Ex.Fr.l a =>
                                                Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))))
                                            ((fun
                                                  (x :
                                                    (_ : Fin (N + 99)) × Fin 3 ⊕
                                                      Fin (N + 98) ⊕
                                                        Fin (N + 97) ⊕
                                                          (_ : Fin (N + 99 + f)) × Fin 3 ⊕
                                                            Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
                                                match x with
                                                | Sum.inl ⟨a, a_1⟩ => PL.N2.Ex.Fr.a a a_1
                                                | Sum.inr (Sum.inl a) => PL.N2.Ex.Fr.b a
                                                | Sum.inr (Sum.inr (Sum.inl a)) => PL.N2.Ex.Fr.c a
                                                | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩))) => PL.N2.Ex.Fr.d a a_1
                                                | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) => PL.N2.Ex.Fr.e a
                                                | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))) =>
                                                  PL.N2.Ex.Fr.g a
                                                | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))) =>
                                                  PL.N2.Ex.Fr.l a)
                                              (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr x_3)))))) =
                                          Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr x_3)))))
                                      x_3
                                      (fun (val : Fin (N + 97)) (h : x_3 = Sum.inl val) ↦
                                        Eq.symm h ▸
                                          Eq.refl
                                            ((fun (x : PL.N2.Ex.Fr N f) ↦
                                                match x with
                                                | PL.N2.Ex.Fr.a a a_1 => Sum.inl ⟨a, a_1⟩
                                                | PL.N2.Ex.Fr.b a => Sum.inr (Sum.inl a)
                                                | PL.N2.Ex.Fr.c a => Sum.inr (Sum.inr (Sum.inl a))
                                                | PL.N2.Ex.Fr.d a a_1 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩)))
                                                | PL.N2.Ex.Fr.e a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
                                                | PL.N2.Ex.Fr.g a =>
                                                  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
                                                | PL.N2.Ex.Fr.l a =>
                                                  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))))
                                              ((fun
                                                    (x :
                                                      (_ : Fin (N + 99)) × Fin 3 ⊕
                                                        Fin (N + 98) ⊕
                                                          Fin (N + 97) ⊕
                                                            (_ : Fin (N + 99 + f)) × Fin 3 ⊕
                                                              Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
                                                  match x with
                                                  | Sum.inl ⟨a, a_1⟩ => PL.N2.Ex.Fr.a a a_1
                                                  | Sum.inr (Sum.inl a) => PL.N2.Ex.Fr.b a
                                                  | Sum.inr (Sum.inr (Sum.inl a)) => PL.N2.Ex.Fr.c a
                                                  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩))) =>
                                                    PL.N2.Ex.Fr.d a a_1
                                                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) => PL.N2.Ex.Fr.e a
                                                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))) =>
                                                    PL.N2.Ex.Fr.g a
                                                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))) =>
                                                    PL.N2.Ex.Fr.l a)
                                                (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl val)))))))))
                                      (fun (x : Fin 3) (h : x_3 = Sum.inr x) ↦
                                        Eq.symm h ▸
                                          Eq.refl
                                            ((fun (x : PL.N2.Ex.Fr N f) ↦
                                                match x with
                                                | PL.N2.Ex.Fr.a a a_1 => Sum.inl ⟨a, a_1⟩
                                                | PL.N2.Ex.Fr.b a => Sum.inr (Sum.inl a)
                                                | PL.N2.Ex.Fr.c a => Sum.inr (Sum.inr (Sum.inl a))
                                                | PL.N2.Ex.Fr.d a a_1 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩)))
                                                | PL.N2.Ex.Fr.e a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
                                                | PL.N2.Ex.Fr.g a =>
                                                  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
                                                | PL.N2.Ex.Fr.l a =>
                                                  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))))
                                              ((fun
                                                    (x :
                                                      (_ : Fin (N + 99)) × Fin 3 ⊕
                                                        Fin (N + 98) ⊕
                                                          Fin (N + 97) ⊕
                                                            (_ : Fin (N + 99 + f)) × Fin 3 ⊕
                                                              Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
                                                  match x with
                                                  | Sum.inl ⟨a, a_1⟩ => PL.N2.Ex.Fr.a a a_1
                                                  | Sum.inr (Sum.inl a) => PL.N2.Ex.Fr.b a
                                                  | Sum.inr (Sum.inr (Sum.inl a)) => PL.N2.Ex.Fr.c a
                                                  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩))) =>
                                                    PL.N2.Ex.Fr.d a a_1
                                                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) => PL.N2.Ex.Fr.e a
                                                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))) =>
                                                    PL.N2.Ex.Fr.g a
                                                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))) =>
                                                    PL.N2.Ex.Fr.l a)
                                                (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr x)))))))))
                                      (Eq.refl x_3))
                                (Eq.refl x))
                          (Eq.refl x_2))
                    (Eq.refl x))
              (Eq.refl x_1))
        (Eq.refl x),
    right_inv := fun (x : PL.N2.Ex.Fr N f) ↦
      PL.N2.Ex.Fr.casesOn (motive := fun (t : PL.N2.Ex.Fr N f) ↦
        x = t →
          (fun
                  (x :
                    (_ : Fin (N + 99)) × Fin 3 ⊕
                      Fin (N + 98) ⊕
                        Fin (N + 97) ⊕ (_ : Fin (N + 99 + f)) × Fin 3 ⊕ Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
                match x with
                | Sum.inl ⟨a, a_1⟩ => PL.N2.Ex.Fr.a a a_1
                | Sum.inr (Sum.inl a) => PL.N2.Ex.Fr.b a
                | Sum.inr (Sum.inr (Sum.inl a)) => PL.N2.Ex.Fr.c a
                | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩))) => PL.N2.Ex.Fr.d a a_1
                | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) => PL.N2.Ex.Fr.e a
                | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))) => PL.N2.Ex.Fr.g a
                | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))) => PL.N2.Ex.Fr.l a)
              ((fun (x : PL.N2.Ex.Fr N f) ↦
                  match x with
                  | PL.N2.Ex.Fr.a a a_1 => Sum.inl ⟨a, a_1⟩
                  | PL.N2.Ex.Fr.b a => Sum.inr (Sum.inl a)
                  | PL.N2.Ex.Fr.c a => Sum.inr (Sum.inr (Sum.inl a))
                  | PL.N2.Ex.Fr.d a a_1 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩)))
                  | PL.N2.Ex.Fr.e a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
                  | PL.N2.Ex.Fr.g a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
                  | PL.N2.Ex.Fr.l a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))))
                x) =
            x)
        x
        (fun (z : Fin (N + 99)) (s : Fin 3) (h : x = PL.N2.Ex.Fr.a z s) ↦
          Eq.symm h ▸
            Eq.refl
              ((fun
                    (x :
                      (_ : Fin (N + 99)) × Fin 3 ⊕
                        Fin (N + 98) ⊕
                          Fin (N + 97) ⊕ (_ : Fin (N + 99 + f)) × Fin 3 ⊕ Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
                  match x with
                  | Sum.inl ⟨a, a_1⟩ => PL.N2.Ex.Fr.a a a_1
                  | Sum.inr (Sum.inl a) => PL.N2.Ex.Fr.b a
                  | Sum.inr (Sum.inr (Sum.inl a)) => PL.N2.Ex.Fr.c a
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩))) => PL.N2.Ex.Fr.d a a_1
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) => PL.N2.Ex.Fr.e a
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))) => PL.N2.Ex.Fr.g a
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))) => PL.N2.Ex.Fr.l a)
                ((fun (x : PL.N2.Ex.Fr N f) ↦
                    match x with
                    | PL.N2.Ex.Fr.a a a_1 => Sum.inl ⟨a, a_1⟩
                    | PL.N2.Ex.Fr.b a => Sum.inr (Sum.inl a)
                    | PL.N2.Ex.Fr.c a => Sum.inr (Sum.inr (Sum.inl a))
                    | PL.N2.Ex.Fr.d a a_1 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩)))
                    | PL.N2.Ex.Fr.e a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
                    | PL.N2.Ex.Fr.g a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
                    | PL.N2.Ex.Fr.l a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))))
                  (PL.N2.Ex.Fr.a z s))))
        (fun (z : Fin (N + 98)) (h : x = PL.N2.Ex.Fr.b z) ↦
          Eq.symm h ▸
            Eq.refl
              ((fun
                    (x :
                      (_ : Fin (N + 99)) × Fin 3 ⊕
                        Fin (N + 98) ⊕
                          Fin (N + 97) ⊕ (_ : Fin (N + 99 + f)) × Fin 3 ⊕ Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
                  match x with
                  | Sum.inl ⟨a, a_1⟩ => PL.N2.Ex.Fr.a a a_1
                  | Sum.inr (Sum.inl a) => PL.N2.Ex.Fr.b a
                  | Sum.inr (Sum.inr (Sum.inl a)) => PL.N2.Ex.Fr.c a
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩))) => PL.N2.Ex.Fr.d a a_1
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) => PL.N2.Ex.Fr.e a
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))) => PL.N2.Ex.Fr.g a
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))) => PL.N2.Ex.Fr.l a)
                ((fun (x : PL.N2.Ex.Fr N f) ↦
                    match x with
                    | PL.N2.Ex.Fr.a a a_1 => Sum.inl ⟨a, a_1⟩
                    | PL.N2.Ex.Fr.b a => Sum.inr (Sum.inl a)
                    | PL.N2.Ex.Fr.c a => Sum.inr (Sum.inr (Sum.inl a))
                    | PL.N2.Ex.Fr.d a a_1 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩)))
                    | PL.N2.Ex.Fr.e a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
                    | PL.N2.Ex.Fr.g a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
                    | PL.N2.Ex.Fr.l a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))))
                  (PL.N2.Ex.Fr.b z))))
        (fun (z : Fin (N + 97)) (h : x = PL.N2.Ex.Fr.c z) ↦
          Eq.symm h ▸
            Eq.refl
              ((fun
                    (x :
                      (_ : Fin (N + 99)) × Fin 3 ⊕
                        Fin (N + 98) ⊕
                          Fin (N + 97) ⊕ (_ : Fin (N + 99 + f)) × Fin 3 ⊕ Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
                  match x with
                  | Sum.inl ⟨a, a_1⟩ => PL.N2.Ex.Fr.a a a_1
                  | Sum.inr (Sum.inl a) => PL.N2.Ex.Fr.b a
                  | Sum.inr (Sum.inr (Sum.inl a)) => PL.N2.Ex.Fr.c a
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩))) => PL.N2.Ex.Fr.d a a_1
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) => PL.N2.Ex.Fr.e a
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))) => PL.N2.Ex.Fr.g a
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))) => PL.N2.Ex.Fr.l a)
                ((fun (x : PL.N2.Ex.Fr N f) ↦
                    match x with
                    | PL.N2.Ex.Fr.a a a_1 => Sum.inl ⟨a, a_1⟩
                    | PL.N2.Ex.Fr.b a => Sum.inr (Sum.inl a)
                    | PL.N2.Ex.Fr.c a => Sum.inr (Sum.inr (Sum.inl a))
                    | PL.N2.Ex.Fr.d a a_1 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩)))
                    | PL.N2.Ex.Fr.e a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
                    | PL.N2.Ex.Fr.g a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
                    | PL.N2.Ex.Fr.l a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))))
                  (PL.N2.Ex.Fr.c z))))
        (fun (t : Fin (N + 99 + f)) (s : Fin 3) (h : x = PL.N2.Ex.Fr.d t s) ↦
          Eq.symm h ▸
            Eq.refl
              ((fun
                    (x :
                      (_ : Fin (N + 99)) × Fin 3 ⊕
                        Fin (N + 98) ⊕
                          Fin (N + 97) ⊕ (_ : Fin (N + 99 + f)) × Fin 3 ⊕ Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
                  match x with
                  | Sum.inl ⟨a, a_1⟩ => PL.N2.Ex.Fr.a a a_1
                  | Sum.inr (Sum.inl a) => PL.N2.Ex.Fr.b a
                  | Sum.inr (Sum.inr (Sum.inl a)) => PL.N2.Ex.Fr.c a
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩))) => PL.N2.Ex.Fr.d a a_1
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) => PL.N2.Ex.Fr.e a
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))) => PL.N2.Ex.Fr.g a
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))) => PL.N2.Ex.Fr.l a)
                ((fun (x : PL.N2.Ex.Fr N f) ↦
                    match x with
                    | PL.N2.Ex.Fr.a a a_1 => Sum.inl ⟨a, a_1⟩
                    | PL.N2.Ex.Fr.b a => Sum.inr (Sum.inl a)
                    | PL.N2.Ex.Fr.c a => Sum.inr (Sum.inr (Sum.inl a))
                    | PL.N2.Ex.Fr.d a a_1 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩)))
                    | PL.N2.Ex.Fr.e a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
                    | PL.N2.Ex.Fr.g a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
                    | PL.N2.Ex.Fr.l a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))))
                  (PL.N2.Ex.Fr.d t s))))
        (fun (i : Fin (N + 98)) (h : x = PL.N2.Ex.Fr.e i) ↦
          Eq.symm h ▸
            Eq.refl
              ((fun
                    (x :
                      (_ : Fin (N + 99)) × Fin 3 ⊕
                        Fin (N + 98) ⊕
                          Fin (N + 97) ⊕ (_ : Fin (N + 99 + f)) × Fin 3 ⊕ Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
                  match x with
                  | Sum.inl ⟨a, a_1⟩ => PL.N2.Ex.Fr.a a a_1
                  | Sum.inr (Sum.inl a) => PL.N2.Ex.Fr.b a
                  | Sum.inr (Sum.inr (Sum.inl a)) => PL.N2.Ex.Fr.c a
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩))) => PL.N2.Ex.Fr.d a a_1
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) => PL.N2.Ex.Fr.e a
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))) => PL.N2.Ex.Fr.g a
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))) => PL.N2.Ex.Fr.l a)
                ((fun (x : PL.N2.Ex.Fr N f) ↦
                    match x with
                    | PL.N2.Ex.Fr.a a a_1 => Sum.inl ⟨a, a_1⟩
                    | PL.N2.Ex.Fr.b a => Sum.inr (Sum.inl a)
                    | PL.N2.Ex.Fr.c a => Sum.inr (Sum.inr (Sum.inl a))
                    | PL.N2.Ex.Fr.d a a_1 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩)))
                    | PL.N2.Ex.Fr.e a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
                    | PL.N2.Ex.Fr.g a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
                    | PL.N2.Ex.Fr.l a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))))
                  (PL.N2.Ex.Fr.e i))))
        (fun (i : Fin (N + 97)) (h : x = PL.N2.Ex.Fr.g i) ↦
          Eq.symm h ▸
            Eq.refl
              ((fun
                    (x :
                      (_ : Fin (N + 99)) × Fin 3 ⊕
                        Fin (N + 98) ⊕
                          Fin (N + 97) ⊕ (_ : Fin (N + 99 + f)) × Fin 3 ⊕ Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
                  match x with
                  | Sum.inl ⟨a, a_1⟩ => PL.N2.Ex.Fr.a a a_1
                  | Sum.inr (Sum.inl a) => PL.N2.Ex.Fr.b a
                  | Sum.inr (Sum.inr (Sum.inl a)) => PL.N2.Ex.Fr.c a
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩))) => PL.N2.Ex.Fr.d a a_1
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) => PL.N2.Ex.Fr.e a
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))) => PL.N2.Ex.Fr.g a
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))) => PL.N2.Ex.Fr.l a)
                ((fun (x : PL.N2.Ex.Fr N f) ↦
                    match x with
                    | PL.N2.Ex.Fr.a a a_1 => Sum.inl ⟨a, a_1⟩
                    | PL.N2.Ex.Fr.b a => Sum.inr (Sum.inl a)
                    | PL.N2.Ex.Fr.c a => Sum.inr (Sum.inr (Sum.inl a))
                    | PL.N2.Ex.Fr.d a a_1 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩)))
                    | PL.N2.Ex.Fr.e a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
                    | PL.N2.Ex.Fr.g a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
                    | PL.N2.Ex.Fr.l a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))))
                  (PL.N2.Ex.Fr.g i))))
        (fun (q : Fin 3) (h : x = PL.N2.Ex.Fr.l q) ↦
          Eq.symm h ▸
            Eq.refl
              ((fun
                    (x :
                      (_ : Fin (N + 99)) × Fin 3 ⊕
                        Fin (N + 98) ⊕
                          Fin (N + 97) ⊕ (_ : Fin (N + 99 + f)) × Fin 3 ⊕ Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3) ↦
                  match x with
                  | Sum.inl ⟨a, a_1⟩ => PL.N2.Ex.Fr.a a a_1
                  | Sum.inr (Sum.inl a) => PL.N2.Ex.Fr.b a
                  | Sum.inr (Sum.inr (Sum.inl a)) => PL.N2.Ex.Fr.c a
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩))) => PL.N2.Ex.Fr.d a a_1
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) => PL.N2.Ex.Fr.e a
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))) => PL.N2.Ex.Fr.g a
                  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))) => PL.N2.Ex.Fr.l a)
                ((fun (x : PL.N2.Ex.Fr N f) ↦
                    match x with
                    | PL.N2.Ex.Fr.a a a_1 => Sum.inl ⟨a, a_1⟩
                    | PL.N2.Ex.Fr.b a => Sum.inr (Sum.inl a)
                    | PL.N2.Ex.Fr.c a => Sum.inr (Sum.inr (Sum.inl a))
                    | PL.N2.Ex.Fr.d a a_1 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, a_1⟩)))
                    | PL.N2.Ex.Fr.e a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
                    | PL.N2.Ex.Fr.g a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
                    | PL.N2.Ex.Fr.l a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a))))))
                  (PL.N2.Ex.Fr.l q))))
        (Eq.refl x) }
```

Uses: [`PL.N2.Ex.Fr`](#def-pl-n2-ex-fr).

<a id="def-pl-n2-ex-qd"></a>
**`PL.N2.Ex.qd`** (line 35). `α (x - p)(x - q) + β (z - p')(z - q') + c` at the cell `(x, z)`.

```lean
def PL.N2.Ex.qd : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → PL.N2.Ex.Pl →ᵃ[ℝ] ℝ :=
fun (α p q β p' q' c : ℝ) ↦ PL.N2.Ex.af α (-(α * (p + q))) β (-(β * (p' + q'))) (α * (p * q) + β * (p' * q') + c)
```

Uses: [`PL.N2.Ex.af`](#def-pl-n2-ex-af), [`PL.N2.Ex.Pl`](#def-pl-n2-ex-pl).

<a id="def-pl-n2-ex-cd"></a>
**`PL.N2.Ex.cD`** (line 41). The caps with the names `D`, `D'`, `X`, `X'`, `E`, `L₁`, `L₂`, `L₃` in [MF, Table "caps with integer zeros"].

```lean
def PL.N2.Ex.cD : ℤ → ℤ → PL.N2.Ex.Pl →ᵃ[ℝ] ℝ :=
fun (i j : ℤ) ↦ PL.N2.Ex.qd (1 / 2) (↑i) (↑i + 1) 1 (↑j) (↑j) (-1)
```

Uses: [`PL.N2.Ex.qd`](#def-pl-n2-ex-qd), [`PL.N2.Ex.Pl`](#def-pl-n2-ex-pl).

<a id="def-pl-n2-ex-cd-prime"></a>
**`PL.N2.Ex.cD'`** (line 44). The frame cap `D'` as an affine function on the pair of planes; at the cell `(x, z)` its value is given by `qd`.

```lean
def PL.N2.Ex.cD' : ℤ → ℤ → PL.N2.Ex.Pl →ᵃ[ℝ] ℝ :=
fun (i j : ℤ) ↦ PL.N2.Ex.qd 1 (↑i) (↑i) (1 / 2) (↑j) (↑j + 1) (-1)
```

Uses: [`PL.N2.Ex.qd`](#def-pl-n2-ex-qd), [`PL.N2.Ex.Pl`](#def-pl-n2-ex-pl).

<a id="def-pl-n2-ex-cx"></a>
**`PL.N2.Ex.cX`** (line 46). The frame cap `X` as an affine function on the pair of planes; at the cell `(x, z)` its value is given by `qd`.

```lean
def PL.N2.Ex.cX : ℤ → ℤ → PL.N2.Ex.Pl →ᵃ[ℝ] ℝ :=
fun (i j : ℤ) ↦ PL.N2.Ex.qd (1 / 3) (↑i) (↑i) 1 (↑j) (↑j) (-4 / 3)
```

Uses: [`PL.N2.Ex.qd`](#def-pl-n2-ex-qd), [`PL.N2.Ex.Pl`](#def-pl-n2-ex-pl).

<a id="def-pl-n2-ex-cx-prime"></a>
**`PL.N2.Ex.cX'`** (line 48). The frame cap `X'` as an affine function on the pair of planes; at the cell `(x, z)` its value is given by `qd`.

```lean
def PL.N2.Ex.cX' : ℤ → ℤ → PL.N2.Ex.Pl →ᵃ[ℝ] ℝ :=
fun (i j : ℤ) ↦ PL.N2.Ex.qd 1 (↑i) (↑i) (1 / 3) (↑j) (↑j) (-4 / 3)
```

Uses: [`PL.N2.Ex.qd`](#def-pl-n2-ex-qd), [`PL.N2.Ex.Pl`](#def-pl-n2-ex-pl).

<a id="def-pl-n2-ex-ce"></a>
**`PL.N2.Ex.cE`** (line 50). The frame cap `E` of a column `x` between its neighbours `l` and `r` as an affine function on the pair of planes; at the cell `(x, z)` its value is given by `qd`.

```lean
def PL.N2.Ex.cE : ℝ → ℝ → ℝ → ℤ → PL.N2.Ex.Pl →ᵃ[ℝ] ℝ :=
fun (l x r : ℝ) (j : ℤ) ↦ PL.N2.Ex.qd (1 / ((x - l) * (r - x))) l r (1 / 2) (↑j) (↑j + 1) 0
```

Uses: [`PL.N2.Ex.qd`](#def-pl-n2-ex-qd), [`PL.N2.Ex.Pl`](#def-pl-n2-ex-pl).

<a id="def-pl-n2-ex-cl1"></a>
**`PL.N2.Ex.cL1`** (line 52). The frame cap `L₁` as an affine function on the pair of planes; at the cell `(x, z)` its value is given by `qd`.

```lean
def PL.N2.Ex.cL1 : ℤ → ℤ → PL.N2.Ex.Pl →ᵃ[ℝ] ℝ :=
fun (i j : ℤ) ↦ PL.N2.Ex.qd 15 (↑i) (↑i) 1 (↑j) (↑j) (-64)
```

Uses: [`PL.N2.Ex.qd`](#def-pl-n2-ex-qd), [`PL.N2.Ex.Pl`](#def-pl-n2-ex-pl).

<a id="def-pl-n2-ex-cl2"></a>
**`PL.N2.Ex.cL2`** (line 54). The frame cap `L₂` as an affine function on the pair of planes; at the cell `(x, z)` its value is given by `qd`.

```lean
def PL.N2.Ex.cL2 : ℤ → ℤ → PL.N2.Ex.Pl →ᵃ[ℝ] ℝ :=
fun (i j : ℤ) ↦ PL.N2.Ex.qd 15 (↑i) (↑i) 4 (↑j) (↑j) (-256)
```

Uses: [`PL.N2.Ex.qd`](#def-pl-n2-ex-qd), [`PL.N2.Ex.Pl`](#def-pl-n2-ex-pl).

<a id="def-pl-n2-ex-cl3"></a>
**`PL.N2.Ex.cL3`** (line 56). The frame cap `L₃` as an affine function on the pair of planes; at the cell `(x, z)` its value is given by `qd`.

```lean
def PL.N2.Ex.cL3 : ℤ → ℤ → PL.N2.Ex.Pl →ᵃ[ℝ] ℝ :=
fun (i j : ℤ) ↦ PL.N2.Ex.qd 1 (↑i) (↑i) 15 (↑j) (↑j) (-64)
```

Uses: [`PL.N2.Ex.qd`](#def-pl-n2-ex-qd), [`PL.N2.Ex.Pl`](#def-pl-n2-ex-pl).

<a id="def-pl-n2-ex-fr"></a>
**`PL.N2.Ex.Fr`** (line 58). The names of the frame caps: the seven types of Table `tab:frame`.

```lean
inductive PL.N2.Ex.Fr : ℕ → ℕ → Type
number of parameters: 2
constructors:
PL.N2.Ex.Fr.a : {N f : ℕ} → Fin (N + 99) → Fin 3 → PL.N2.Ex.Fr N f
PL.N2.Ex.Fr.b : {N f : ℕ} → Fin (N + 98) → PL.N2.Ex.Fr N f
PL.N2.Ex.Fr.c : {N f : ℕ} → Fin (N + 97) → PL.N2.Ex.Fr N f
PL.N2.Ex.Fr.d : {N f : ℕ} → Fin (N + 99 + f) → Fin 3 → PL.N2.Ex.Fr N f
PL.N2.Ex.Fr.e : {N f : ℕ} → Fin (N + 98) → PL.N2.Ex.Fr N f
PL.N2.Ex.Fr.g : {N f : ℕ} → Fin (N + 97) → PL.N2.Ex.Fr N f
PL.N2.Ex.Fr.l : {N f : ℕ} → Fin 3 → PL.N2.Ex.Fr N f
```

<a id="def-pl-n2-ex-instfintypefr"></a>
**`PL.N2.Ex.instFintypeFr`** (line 68). The set of the names of the frame caps is finite.

```lean
@[instance_reducible] def PL.N2.Ex.instFintypeFr : {N f : ℕ} → Fintype (PL.N2.Ex.Fr N f) :=
fun {N f : ℕ} ↦
  Fintype.ofEquiv
    ((_ : Fin (N + 99)) × Fin 3 ⊕
      Fin (N + 98) ⊕ Fin (N + 97) ⊕ (_ : Fin (N + 99 + f)) × Fin 3 ⊕ Fin (N + 98) ⊕ Fin (N + 97) ⊕ Fin 3)
    (PL.N2.Ex.Fr.proxyTypeEquiv N f)
```

Uses: [`PL.N2.Ex.Fr.proxyTypeEquiv`](#def-pl-n2-ex-fr-proxytypeequiv), [`PL.N2.Ex.Fr`](#def-pl-n2-ex-fr).

<a id="def-pl-n2-ex-nn"></a>
**`PL.N2.Ex.nn`** (line 70). The numbers `n(z)` and `m(x)`, the second one as a function of the code `⌊x⌋ + ⌈x⌉` of `x`.

```lean
def PL.N2.Ex.nn : ℕ → ℤ → ℤ :=
fun (N : ℕ) (z : ℤ) ↦ if ↑N + 57 ≤ z ∧ z ≤ ↑N + 97 then ↑N + 60 else ↑N
```

<a id="def-pl-n2-ex-mm"></a>
**`PL.N2.Ex.mm`** (line 73). The number `m(x)`, as a function of the code of `x`: `N + 60` if the code is from `2(N - 3)` to `2(N + 37)`, and `N` in the other cases.

```lean
def PL.N2.Ex.mm : ℕ → ℤ → ℤ :=
fun (N : ℕ) (e : ℤ) ↦ if 2 * (↑N - 3) ≤ e ∧ e ≤ 2 * (↑N + 37) then ↑N + 60 else ↑N
```

<a id="def-pl-n2-ex-fcap"></a>
**`PL.N2.Ex.fcap`** (line 87). The frame cap `k`, for the columns `x 0 < x 1 < ...` with the codes `C 0, C 1, ...`; `N = N₁ = M₁`.

```lean
def PL.N2.Ex.fcap : {N f : ℕ} → (ℕ → ℝ) → (ℕ → ℤ) → PL.N2.Ex.Fr N f → PL.N2.Ex.Pl →ᵃ[ℝ] ℝ :=
fun {N f : ℕ} (x : ℕ → ℝ) (C : ℕ → ℤ) (x_1 : PL.N2.Ex.Fr N f) ↦
  match x_1 with
  | PL.N2.Ex.Fr.a z s => PL.N2.Ex.cD (PL.N2.Ex.nn N (↑↑z + 1) + 1 + 4 * ↑↑s + 2 * ((↑↑z + 1) % 2)) (↑↑z + 1)
  | PL.N2.Ex.Fr.b z => PL.N2.Ex.cD' (PL.N2.Ex.nn N (↑↑z + 1) + 15 + 3 * ((↑↑z + 1) % 3)) (↑↑z + 1)
  | PL.N2.Ex.Fr.c z => PL.N2.Ex.cX' (PL.N2.Ex.nn N (↑↑z + 2) + 24 + 3 * ((↑↑z + 2) % 4)) (↑↑z + 2)
  | PL.N2.Ex.Fr.d t s =>
    PL.N2.Ex.cE (x ↑t) (x (↑t + 1)) (x (↑t + 2)) (PL.N2.Ex.mm N (C (↑t + 1)) + 1 + 4 * ↑↑s + 2 * ((↑↑t + 1) % 2))
  | PL.N2.Ex.Fr.e i => PL.N2.Ex.cD (↑↑i + 1) (PL.N2.Ex.mm N (2 * (↑↑i + 1)) + 15 + 3 * ((↑↑i + 1) % 3))
  | PL.N2.Ex.Fr.g i => PL.N2.Ex.cX (↑↑i + 2) (PL.N2.Ex.mm N (2 * (↑↑i + 2)) + 24 + 3 * ((↑↑i + 2) % 4))
  | PL.N2.Ex.Fr.l 0 => PL.N2.Ex.cL1 (↑N + 40) (↑N + 45)
  | PL.N2.Ex.Fr.l 1 => PL.N2.Ex.cL2 (↑N + 48) (↑N + 45)
  | PL.N2.Ex.Fr.l 2 => PL.N2.Ex.cL3 (↑N + 47) (↑N + 56)
```

Uses: [`PL.N2.Ex.cL1`](#def-pl-n2-ex-cl1), [`PL.N2.Ex.cL3`](#def-pl-n2-ex-cl3), [`PL.N2.Ex.cX`](#def-pl-n2-ex-cx), [`PL.N2.Ex.cD'`](#def-pl-n2-ex-cd-prime), [`PL.N2.Ex.mm`](#def-pl-n2-ex-mm), [`PL.N2.Ex.cE`](#def-pl-n2-ex-ce), [`PL.N2.Ex.Fr`](#def-pl-n2-ex-fr), [`PL.N2.Ex.nn`](#def-pl-n2-ex-nn), [`PL.N2.Ex.cL2`](#def-pl-n2-ex-cl2), [`PL.N2.Ex.cX'`](#def-pl-n2-ex-cx-prime), [`PL.N2.Ex.cD`](#def-pl-n2-ex-cd), [`PL.N2.Ex.Pl`](#def-pl-n2-ex-pl).

### File `Library/NamelessSpaces/FactLattice.lean`

<a id="def-pl-n2-ex-af"></a>
**`PL.N2.Ex.af`** (line 43). The affine function `a X + b x + c Z + d z + e` on the plane pair with the coordinates `(x, X), (z, Z)`.

```lean
def PL.N2.Ex.af : ℝ → ℝ → ℝ → ℝ → ℝ → PL.N2.Ex.Pl →ᵃ[ℝ] ℝ :=
fun (a b c d e : ℝ) ↦
  { toFun := fun (p : PL.N2.Ex.Pl) ↦ a * p.1.2 + b * p.1.1 + c * p.2.2 + d * p.2.1 + e,
    linear :=
      { toFun := fun (p : (ℝ × ℝ) × ℝ × ℝ) ↦ a * p.1.2 + b * p.1.1 + c * p.2.2 + d * p.2.1,
        map_add' := PL.N2.Ex.af._proof_1 a b c d, map_smul' := PL.N2.Ex.af._proof_2 a b c d },
    map_vadd' := PL.N2.Ex.af._proof_3 a b c d e }
```

Uses: [`PL.N2.Ex.Pl`](#def-pl-n2-ex-pl).

### File `Library/NamelessSpaces/FiveSteps.lean`

<a id="def-pl-n2-ex-large"></a>
**`PL.N2.Ex.Large`** (line 27). THE POLYTOPE `P` with its `|G|` large hosts `g`, `g ∈ G` (the host at `g v₀`), `d = r + 4`: the vertex `u` of the host `g` has the name `lg (g, u)`, `act` is the map `s` of the paper, and (eq:own): each facet of `P` that contains a side or a cube form of a large host is a facet `q_k = 0` of this host, that is the facet of a vertex `q` of `Q`; the facet of a vertex `q` of `Q` at which a side or a cube form is 0 is a facet of `P`; the number of the other facets of `P` is bounded by `b`.

```lean
structure PL.N2.Ex.Large {r : ℕ} (H : PL.N2.Ex.Host r) (G W : Type) [Group G] (P : W → Fin (r + 4) → ℝ) (b : ℕ) : Type
number of parameters: 7
fields:
  PL.N2.Ex.Large.poly : PU6.IsPolytope P
  PL.N2.Ex.Large.lg : G × H.U → W
  PL.N2.Ex.Large.inj : Function.Injective self.lg
  PL.N2.Ex.Large.act : G →* Equiv.Perm W
  PL.N2.Ex.Large.act_lg : ∀ (g h : G) (u : H.U), (self.act g) (self.lg (h, u)) = self.lg (g * h, u)
  PL.N2.Ex.Large.act_aut : ∀ (g : G), PU6.IsCombIso P P (self.act g)
  PL.N2.Ex.Large.own : ∀ (F : Set W),
      PT4Fin.IsFacet P F →
        ∀ (g : G) (u : H.U),
          H.sideU u ∨ H.cubeU u → self.lg (g, u) ∈ F → ∃ q ∈ H.Ex, F = (fun (u : H.U) ↦ self.lg (g, u)) '' H.zer q
  PL.N2.Ex.Large.isf : ∀ (g : G),
      ∀ q ∈ H.Ex,
        (∃ (u : H.U), (H.sideU u ∨ H.cubeU u) ∧ H.fn u q = 0) →
          PT4Fin.IsFacet P ((fun (u : H.U) ↦ self.lg (g, u)) '' H.zer q)
  PL.N2.Ex.Large.oth : {F : Set W |
          PT4Fin.IsFacet P F ∧ ¬∃ (g : G), ∃ q ∈ H.Ex, F = (fun (u : H.U) ↦ self.lg (g, u)) '' H.zer q}.ncard ≤
      b
constructor:
  PL.N2.Ex.Large.mk {r : ℕ} {H : PL.N2.Ex.Host r} {G W : Type} [Group G] {P : W → Fin (r + 4) → ℝ} {b : ℕ}
    (poly : PU6.IsPolytope P) (lg : G × H.U → W) (inj : Function.Injective lg) (act : G →* Equiv.Perm W)
    (act_lg : ∀ (g h : G) (u : H.U), (act g) (lg (h, u)) = lg (g * h, u))
    (act_aut : ∀ (g : G), PU6.IsCombIso P P (act g))
    (own :
      ∀ (F : Set W),
        PT4Fin.IsFacet P F →
          ∀ (g : G) (u : H.U),
            H.sideU u ∨ H.cubeU u → lg (g, u) ∈ F → ∃ q ∈ H.Ex, F = (fun (u : H.U) ↦ lg (g, u)) '' H.zer q)
    (isf :
      ∀ (g : G),
        ∀ q ∈ H.Ex,
          (∃ (u : H.U), (H.sideU u ∨ H.cubeU u) ∧ H.fn u q = 0) →
            PT4Fin.IsFacet P ((fun (u : H.U) ↦ lg (g, u)) '' H.zer q))
    (oth :
      {F : Set W | PT4Fin.IsFacet P F ∧ ¬∃ (g : G), ∃ q ∈ H.Ex, F = (fun (u : H.U) ↦ lg (g, u)) '' H.zer q}.ncard ≤ b) :
    PL.N2.Ex.Large H G W P b
```

Uses: [`PT4Fin.IsFacet`](#def-pt4fin-isfacet), [`PL.N2.Ex.Host.cubeU`](#def-pl-n2-ex-host-cubeu), [`PU6.IsCombIso`](#def-pu6-iscombiso), [`PL.N2.Ex.Host.Ex`](#def-pl-n2-ex-host-ex), [`PL.N2.Ex.Host.sideU`](#def-pl-n2-ex-host-sideu), [`PL.N2.Ex.Host.fn`](#def-pl-n2-ex-host-fn), [`PL.N2.Ex.Host`](#def-pl-n2-ex-host), [`PL.N2.Ex.Pt`](#def-pl-n2-ex-pt), [`PU6.IsPolytope`](#def-pu6-ispolytope), [`PL.N2.Ex.Host.U`](#def-pl-n2-ex-host-u), [`PL.N2.Ex.Host.zer`](#def-pl-n2-ex-host-zer).

<a id="def-pl-n2-ex-large-fq"></a>
**`PL.N2.Ex.Large.Fq`** (line 47). The facet of the host `g` at the vertex `q` of `Q`.

```lean
def PL.N2.Ex.Large.Fq : {r : ℕ} →
  {G W : Type} →
    [inst : Group G] →
      {H : PL.N2.Ex.Host r} →
        {P : W → Fin (r + 4) → ℝ} → {b : ℕ} → PL.N2.Ex.Large H G W P b → G → PL.N2.Ex.Pt r → Set W :=
fun {r : ℕ} {G W : Type} [Group G] {H : PL.N2.Ex.Host r} {P : W → Fin (r + 4) → ℝ} {b : ℕ}
    (L : PL.N2.Ex.Large H G W P b) (g : G) (q : PL.N2.Ex.Pt r) ↦
  (fun (u : H.U) ↦ L.lg (g, u)) '' H.zer q
```

Uses: [`PL.N2.Ex.Large`](#def-pl-n2-ex-large), [`PL.N2.Ex.Host`](#def-pl-n2-ex-host), [`PL.N2.Ex.Pt`](#def-pl-n2-ex-pt), [`PL.N2.Ex.Host.U`](#def-pl-n2-ex-host-u), [`PL.N2.Ex.Host.zer`](#def-pl-n2-ex-host-zer).

<a id="def-pl-n2-ex-large-side"></a>
**`PL.N2.Ex.Large.Side`** (line 50). The sides and the cube forms of all large hosts.

```lean
def PL.N2.Ex.Large.Side : {r : ℕ} →
  {G W : Type} →
    [inst : Group G] →
      {H : PL.N2.Ex.Host r} → {P : W → Fin (r + 4) → ℝ} → {b : ℕ} → PL.N2.Ex.Large H G W P b → W → Prop :=
fun {r : ℕ} {G W : Type} [Group G] {H : PL.N2.Ex.Host r} {P : W → Fin (r + 4) → ℝ} {b : ℕ}
    (L : PL.N2.Ex.Large H G W P b) (w : W) ↦
  ∃ (g : G) (u : H.U), H.sideU u ∧ w = L.lg (g, u)
```

Uses: [`PL.N2.Ex.Large`](#def-pl-n2-ex-large), [`PL.N2.Ex.Host.sideU`](#def-pl-n2-ex-host-sideu), [`PL.N2.Ex.Host`](#def-pl-n2-ex-host), [`PL.N2.Ex.Host.U`](#def-pl-n2-ex-host-u).

<a id="def-pl-n2-ex-large-cube"></a>
**`PL.N2.Ex.Large.Cube`** (line 53). The vertex `w` of the polytope is a cube form of one of the large hosts.

```lean
def PL.N2.Ex.Large.Cube : {r : ℕ} →
  {G W : Type} →
    [inst : Group G] →
      {H : PL.N2.Ex.Host r} → {P : W → Fin (r + 4) → ℝ} → {b : ℕ} → PL.N2.Ex.Large H G W P b → W → Prop :=
fun {r : ℕ} {G W : Type} [Group G] {H : PL.N2.Ex.Host r} {P : W → Fin (r + 4) → ℝ} {b : ℕ}
    (L : PL.N2.Ex.Large H G W P b) (w : W) ↦
  ∃ (g : G) (u : H.U), H.cubeU u ∧ w = L.lg (g, u)
```

Uses: [`PL.N2.Ex.Host.cubeU`](#def-pl-n2-ex-host-cubeu), [`PL.N2.Ex.Large`](#def-pl-n2-ex-large), [`PL.N2.Ex.Host`](#def-pl-n2-ex-host), [`PL.N2.Ex.Host.U`](#def-pl-n2-ex-host-u).

<a id="def-pl-n2-ex-large-keeps"></a>
**`PL.N2.Ex.Large.Keeps`** (line 543). `α'` maps the sides of `A` of the host at `v₀` to themselves, in their cyclic order up to a rotation or a reflection, and the sides of `B` in the same way, and the set of the cube forms of this host to itself.

```lean
structure PL.N2.Ex.Large.Keeps {r : ℕ} {G W : Type} [Group G] {H : PL.N2.Ex.Host r} {P : W → Fin (r + 4) → ℝ} {b : ℕ}
  (L : PL.N2.Ex.Large H G W P b) (α' : Equiv.Perm W) : Prop
number of parameters: 9
fields:
  PL.N2.Ex.Large.Keeps.a : ∃ (c : Fin H.nA),
      (∀ (i : Fin H.nA), α' (L.lg (1, PL.N2.Ex.Host.U.a i)) = L.lg (1, PL.N2.Ex.Host.U.a (c + i))) ∨
        ∀ (i : Fin H.nA), α' (L.lg (1, PL.N2.Ex.Host.U.a i)) = L.lg (1, PL.N2.Ex.Host.U.a (c - i))
  PL.N2.Ex.Large.Keeps.b : ∃ (c : Fin H.nB),
      (∀ (i : Fin H.nB), α' (L.lg (1, PL.N2.Ex.Host.U.b i)) = L.lg (1, PL.N2.Ex.Host.U.b (c + i))) ∨
        ∀ (i : Fin H.nB), α' (L.lg (1, PL.N2.Ex.Host.U.b i)) = L.lg (1, PL.N2.Ex.Host.U.b (c - i))
  PL.N2.Ex.Large.Keeps.c : ⇑α' '' {w : W | ∃ (i : Fin r) (t : Bool), w = L.lg (1, PL.N2.Ex.Host.U.c i t)} =
      {w : W | ∃ (i : Fin r) (t : Bool), w = L.lg (1, PL.N2.Ex.Host.U.c i t)}
constructor:
  PL.N2.Ex.Large.Keeps.mk {r : ℕ} {G W : Type} [Group G] {H : PL.N2.Ex.Host r} {P : W → Fin (r + 4) → ℝ} {b : ℕ}
    {L : PL.N2.Ex.Large H G W P b} {α' : Equiv.Perm W}
    (a :
      ∃ (c : Fin H.nA),
        (∀ (i : Fin H.nA), α' (L.lg (1, PL.N2.Ex.Host.U.a i)) = L.lg (1, PL.N2.Ex.Host.U.a (c + i))) ∨
          ∀ (i : Fin H.nA), α' (L.lg (1, PL.N2.Ex.Host.U.a i)) = L.lg (1, PL.N2.Ex.Host.U.a (c - i))) :
    (∃ (c : Fin H.nB),
        (∀ (i : Fin H.nB), α' (L.lg (1, PL.N2.Ex.Host.U.b i)) = L.lg (1, PL.N2.Ex.Host.U.b (c + i))) ∨
          ∀ (i : Fin H.nB), α' (L.lg (1, PL.N2.Ex.Host.U.b i)) = L.lg (1, PL.N2.Ex.Host.U.b (c - i))) →
      ∀
        (c :
          ⇑α' '' {w : W | ∃ (i : Fin r) (t : Bool), w = L.lg (1, PL.N2.Ex.Host.U.c i t)} =
            {w : W | ∃ (i : Fin r) (t : Bool), w = L.lg (1, PL.N2.Ex.Host.U.c i t)}),
        L.Keeps α'
```

Uses: [`PL.N2.Ex.Host.nA`](#def-pl-n2-ex-host-na), [`PL.N2.Ex.Host.U`](#def-pl-n2-ex-host-u), [`PL.N2.Ex.Large`](#def-pl-n2-ex-large), [`PL.N2.Ex.Host`](#def-pl-n2-ex-host), [`PL.N2.Ex.Host.nB`](#def-pl-n2-ex-host-nb).

### File `Library/NamelessSpaces/FixedFlag.lean`

<a id="def-pl-n2-flag-completeflag"></a>
**`PL.N2.Flag.CompleteFlag`** (line 27). A complete flag of the `d`-polytope `v`: faces `F 0 ⊂ F 1 ⊂ ... ⊂ F (d-1)`, none of them empty and none of them the whole polytope.

```lean
structure PL.N2.Flag.CompleteFlag {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (F : Fin d → Set V) : Prop
number of parameters: 4
fields:
  PL.N2.Flag.CompleteFlag.face : ∀ (i : Fin d), PU6.IsFace v (F i)
  PL.N2.Flag.CompleteFlag.chain : StrictMono F
  PL.N2.Flag.CompleteFlag.nonempty : ∀ (i : Fin d), (F i).Nonempty
  PL.N2.Flag.CompleteFlag.proper : ∀ (i : Fin d), F i ≠ Set.univ
constructor:
  PL.N2.Flag.CompleteFlag.mk {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {F : Fin d → Set V}
    (face : ∀ (i : Fin d), PU6.IsFace v (F i)) (chain : StrictMono F) (nonempty : ∀ (i : Fin d), (F i).Nonempty)
    (proper : ∀ (i : Fin d), F i ≠ Set.univ) : PL.N2.Flag.CompleteFlag v F
```

Uses: [`PU6.IsFace`](#def-pu6-isface).

### File `Library/NamelessSpaces/GlueDatB.lean`

<a id="def-pl-n2-gl-au"></a>
**`PL.N2.Gl.Au`** (line 67). The vertices outside `V₀`.

```lean
@[reducible] def PL.N2.Gl.Au : {V : Type} → Set V → Type :=
fun {V : Type} (V0 : Set V) ↦ { a : V // a ∉ V0 }
```

<a id="def-pl-n2-gl-fa"></a>
**`PL.N2.Gl.Fa`** (line 76). The names of the facets.

```lean
@[reducible] def PL.N2.Gl.Fa : {m n : ℕ} → {V : Type} → {S : Set (Fin n → ℝ)} → (↑S → V → Fin (m + 1) → ℝ) → Type :=
fun {m n : ℕ} {V : Type} {S : Set (Fin n → ℝ)} (X : ↑S → V → Fin (m + 1) → ℝ) ↦ { Z : Set V // PL.N2.Fc X Z }
```

Uses: [`PL.N2.Fc`](#def-pl-n2-fc).

### File `Library/NamelessSpaces/Glueown.lean`

<a id="def-pl-n2-gl-datx"></a>
**`PL.N2.Gl.DatX`** (line 70). ALL CHOICES: the names `V₀ = G × Q`; the names `P` of the facet forms and of the cuts, and those (`I v`) of the forms at a corner; the cuts `D` of the paper; their vectors `A y p`, `B y v` in `R^(d+1)`; the polytope `K_y` with the vertices outside `V₀` and the vertices of the `P_v`; the region `U_v`; the hosts, in the strong sense: from the construction of the companion paper, one shape for all numbers `N₁, M₁`.

```lean
structure PL.N2.Gl.DatX {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V]
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
  (ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)) (X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ) (V0 : Set V) :
  Type 1
number of parameters: 14
fields:
  PL.N2.Gl.DatX.Q : Type
  PL.N2.Gl.DatX.fQ : Fintype self.Q
  PL.N2.Gl.DatX.φ : G × self.Q → V
  PL.N2.Gl.DatX.φi : Function.Injective self.φ
  PL.N2.Gl.DatX.φr : ∀ (v : V), v ∈ V0 ↔ ∃ (p : G × self.Q), self.φ p = v
  PL.N2.Gl.DatX.φg : ∀ (g : G) (p : G × self.Q), self.φ (PT4.Syd.sh g p) = g • self.φ p
  PL.N2.Gl.DatX.P : Type
  PL.N2.Gl.DatX.fP : Fintype self.P
  PL.N2.Gl.DatX.I : G × self.Q → Type
  PL.N2.Gl.DatX.fI : (v : G × self.Q) → Fintype (self.I v)
  PL.N2.Gl.DatX.r : (v : G × self.Q) → self.I v → self.P
  PL.N2.Gl.DatX.ri : ∀ (v : G × self.Q), Function.Injective (self.r v)
  PL.N2.Gl.DatX.D : PL.N2.CutData G X V0
  PL.N2.Gl.DatX.ν : self.P → PL.N2.FN self.D
  PL.N2.Gl.DatX.νi : Function.Injective self.ν
  PL.N2.Gl.DatX.νF : ∀ (F : PL.N2.Gl.Fa X), ∃ (p : self.P), self.ν p = Sum.inl ↑F
  PL.N2.Gl.DatX.νc : ∀ (p : self.P),
      (∃ (v : G × self.Q), self.ν p ∈ PL.N2.IN self.D (self.φ v)) ∨ ∃ (F : PL.N2.Gl.Fa X), self.ν p = Sum.inl ↑F
  PL.N2.Gl.DatX.A : ↑(PT4.Ari.Basic E0 H0) → self.P → PT4.Dm.EV (m + 2)
  PL.N2.Gl.DatX.hA : ∀ (p : self.P) (y : ↑(PT4.Ari.Basic E0 H0)) (z : PT4Fin.Eh (m + 1)),
      (PL.N2.fm ρ self.D (self.ν p) y) z = self.A y p ⬝ᵥ (PT4.Mf.chM (m + 1)) z
  PL.N2.Gl.DatX.hI : ∀ (v : G × self.Q) (p' : PL.N2.FN self.D),
      p' ∈ PL.N2.IN self.D (self.φ v) ↔ ∃ (i : self.I v), self.ν (self.r v i) = p'
  PL.N2.Gl.DatX.B : ↑(PT4.Ari.Basic E0 H0) → G × self.Q → PT4.Dm.EV (m + 2)
  PL.N2.Gl.DatX.hB : ∀ (v : G × self.Q) (y : ↑(PT4.Ari.Basic E0 H0)) (z : PT4Fin.Eh (m + 1)),
      (PL.N2.hv self.D 40 (self.φ v) y) z = self.B y v ⬝ᵥ (PT4.Mf.chM (m + 1)) z
  PL.N2.Gl.DatX.W : G × self.Q → Type
  PL.N2.Gl.DatX.fW : (v : G × self.Q) → Fintype (self.W v)
  PL.N2.Gl.DatX.xx : ↑(PT4.Ari.Basic E0 H0) → (v : G × self.Q) → self.W v → PT4.Dm.EV (m + 2)
  PL.N2.Gl.DatX.polK : ∀ (y : ↑(PT4.Ari.Basic E0 H0)),
      PT4.Dm.Pol (PL.N2.St.xK (fun (b : PL.N2.Gl.Au V0) ↦ PT4.Mf.hm (X y) ↑b) (self.xx y))
        (Sum.elim (self.A y) (self.B y))
  PL.N2.Gl.DatX.tA : ∀ (y : ↑(PT4.Ari.Basic E0 H0)) (p : self.P) (b : PL.N2.Gl.Au V0),
      self.A y p ⬝ᵥ PT4.Mf.hm (X y) ↑b = 0 → ∃ (F : PL.N2.Gl.Fa X), self.ν p = Sum.inl ↑F
  PL.N2.Gl.DatX.tB1 : ∀ (y : ↑(PT4.Ari.Basic E0 H0)) (v : G × self.Q) (b : PL.N2.Gl.Au V0),
      self.B y v ⬝ᵥ PT4.Mf.hm (X y) ↑b ≠ 0
  PL.N2.Gl.DatX.tB2 : ∀ (y : ↑(PT4.Ari.Basic E0 H0)) (v : G × self.Q) (a : self.W v), self.B y v ⬝ᵥ self.xx y v a = 0
  PL.N2.Gl.DatX.hU : ∀ (y : ↑(PT4.Ari.Basic E0 H0)) (v : G × self.Q) (z : Fin (m + 2) → ℝ),
      z ≠ 0 →
        self.B y v ⬝ᵥ z ≤ 0 →
          (∀ (i : self.I v), 0 ≤ self.A y (self.r v i) ⬝ᵥ z) →
            0 < z 0 ∧
              (∀ (p : self.P), (∀ (i : self.I v), self.r v i ≠ p) → 0 < self.A y p ⬝ᵥ z) ∧
                ∀ (v' : G × self.Q), v' ≠ v → 0 < self.B y v' ⬝ᵥ z
  PL.N2.Gl.DatX.srv : ∀ (v : G × self.Q),
      PL.N2.St.FServedX E0 H0 (fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ self.B y v)
        fun (y : ↑(PT4.Ari.Basic E0 H0)) (i : self.I v) ↦ self.A y (self.r v i)
constructor:
  PL.N2.Gl.DatX.mk {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V]
    {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G ↑(PT4.Ari.Basic E0 H0)]
    {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)} {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ} {V0 : Set V}
    (Q : Type) [fQ : Fintype Q] (φ : G × Q → V) (φi : Function.Injective φ)
    (φr : ∀ (v : V), v ∈ V0 ↔ ∃ (p : G × Q), φ p = v) (φg : ∀ (g : G) (p : G × Q), φ (PT4.Syd.sh g p) = g • φ p)
    (P : Type) [fP : Fintype P] (I : G × Q → Type) [fI : (v : G × Q) → Fintype (I v)] (r : (v : G × Q) → I v → P)
    (ri : ∀ (v : G × Q), Function.Injective (r v)) (D : PL.N2.CutData G X V0) (ν : P → PL.N2.FN D)
    (νi : Function.Injective ν) (νF : ∀ (F : PL.N2.Gl.Fa X), ∃ (p : P), ν p = Sum.inl ↑F)
    (νc : ∀ (p : P), (∃ (v : G × Q), ν p ∈ PL.N2.IN D (φ v)) ∨ ∃ (F : PL.N2.Gl.Fa X), ν p = Sum.inl ↑F)
    (A : ↑(PT4.Ari.Basic E0 H0) → P → PT4.Dm.EV (m + 2))
    (hA :
      ∀ (p : P) (y : ↑(PT4.Ari.Basic E0 H0)) (z : PT4Fin.Eh (m + 1)),
        (PL.N2.fm ρ D (ν p) y) z = A y p ⬝ᵥ (PT4.Mf.chM (m + 1)) z)
    (hI : ∀ (v : G × Q) (p' : PL.N2.FN D), p' ∈ PL.N2.IN D (φ v) ↔ ∃ (i : I v), ν (r v i) = p')
    (B : ↑(PT4.Ari.Basic E0 H0) → G × Q → PT4.Dm.EV (m + 2))
    (hB :
      ∀ (v : G × Q) (y : ↑(PT4.Ari.Basic E0 H0)) (z : PT4Fin.Eh (m + 1)),
        (PL.N2.hv D 40 (φ v) y) z = B y v ⬝ᵥ (PT4.Mf.chM (m + 1)) z)
    (W : G × Q → Type) [fW : (v : G × Q) → Fintype (W v)]
    (xx : ↑(PT4.Ari.Basic E0 H0) → (v : G × Q) → W v → PT4.Dm.EV (m + 2))
    (polK :
      ∀ (y : ↑(PT4.Ari.Basic E0 H0)),
        PT4.Dm.Pol (PL.N2.St.xK (fun (b : PL.N2.Gl.Au V0) ↦ PT4.Mf.hm (X y) ↑b) (xx y)) (Sum.elim (A y) (B y)))
    (tA :
      ∀ (y : ↑(PT4.Ari.Basic E0 H0)) (p : P) (b : PL.N2.Gl.Au V0),
        A y p ⬝ᵥ PT4.Mf.hm (X y) ↑b = 0 → ∃ (F : PL.N2.Gl.Fa X), ν p = Sum.inl ↑F)
    (tB1 : ∀ (y : ↑(PT4.Ari.Basic E0 H0)) (v : G × Q) (b : PL.N2.Gl.Au V0), B y v ⬝ᵥ PT4.Mf.hm (X y) ↑b ≠ 0)
    (tB2 : ∀ (y : ↑(PT4.Ari.Basic E0 H0)) (v : G × Q) (a : W v), B y v ⬝ᵥ xx y v a = 0)
    (hU :
      ∀ (y : ↑(PT4.Ari.Basic E0 H0)) (v : G × Q) (z : Fin (m + 2) → ℝ),
        z ≠ 0 →
          B y v ⬝ᵥ z ≤ 0 →
            (∀ (i : I v), 0 ≤ A y (r v i) ⬝ᵥ z) →
              0 < z 0 ∧
                (∀ (p : P), (∀ (i : I v), r v i ≠ p) → 0 < A y p ⬝ᵥ z) ∧ ∀ (v' : G × Q), v' ≠ v → 0 < B y v' ⬝ᵥ z)
    (srv :
      ∀ (v : G × Q),
        PL.N2.St.FServedX E0 H0 (fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ B y v) fun (y : ↑(PT4.Ari.Basic E0 H0)) (i : I v) ↦
          A y (r v i)) :
    PL.N2.Gl.DatX ρ X V0
```

Uses: [`PT4.Ari.Basic`](#def-pt4-ari-basic), [`PL.N2.St.xK`](#def-pl-n2-st-xk), [`PL.N2.CutData`](#def-pl-n2-cutdata), [`PL.N2.Fc`](#def-pl-n2-fc), [`PL.N2.fm`](#def-pl-n2-fm), [`PL.N2.Gl.Au`](#def-pl-n2-gl-au), [`PL.N2.Gl.Fa`](#def-pl-n2-gl-fa), [`PT4.Mf.hm`](#def-pt4-mf-hm), [`PL.N2.St.FServedX`](#def-pl-n2-st-fservedx), [`PT4.Dm.EV`](#def-pt4-dm-ev), [`PL.N2.Idx`](#def-pl-n2-idx), [`PL.N2.turn`](#def-pl-n2-turn), [`PT4.Syd.sh`](#def-pt4-syd-sh), [`PT4.Dm.Pol`](#def-pt4-dm-pol), [`PL.N2.IN`](#def-pl-n2-in), [`PT4.Mf.chM`](#def-pt4-mf-chm), [`PT4Fin.Eh`](#def-pt4fin-eh), [`PT4.Jc.iW`](#def-pt4-jc-iw), [`PL.N2.hv`](#def-pl-n2-hv), [`PL.N2.FN`](#def-pl-n2-fn).

### File `Library/NamelessSpaces/GroupCarrier.lean`

<a id="def-pl-n1-edge0"></a>
**`PL.N1.Edge0`** (line 35). An edge of the graph Γ_0 of the polytope with the vertices X: a face with two vertices, both in V0.

```lean
def PL.N1.Edge0 : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Set V → V → V → Prop :=
fun {V : Type} {d : ℕ} (X : V → Fin d → ℝ) (V0 : Set V) (a b : V) ↦ a ∈ V0 ∧ b ∈ V0 ∧ a ≠ b ∧ PU6.IsFace X {a, b}
```

Uses: [`PU6.IsFace`](#def-pu6-isface).

<a id="def-pl-n1-forms0"></a>
**`PL.N1.Forms0`** (line 38). The forms of the facets that contain a and a vertex in V0.

```lean
def PL.N1.Forms0 : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Set V → V → Set (Module.Dual ℝ (PT4Fin.Eh d)) :=
fun {V : Type} {d : ℕ} (X : V → Fin d → ℝ) (V0 : Set V) (a : V) ↦
  {f : Module.Dual ℝ (PT4Fin.Eh d) |
    ∃ (F : Set V),
      PT4Fin.IsFacet X F ∧ a ∈ F ∧ (F ∩ V0).Nonempty ∧ ∀ (b : V), 0 ≤ f (1, X b) ∧ (f (1, X b) = 0 ↔ b ∈ F)}
```

Uses: [`PT4Fin.IsFacet`](#def-pt4fin-isfacet), [`PT4Fin.Eh`](#def-pt4fin-eh).

<a id="def-pl-n1-gcarrier"></a>
**`PL.N1.GCarrier`** (line 42). A G-CARRIER over the set S.

```lean
structure PL.N1.GCarrier {G : Type} [Group G] {d : ℕ} (ρ : G →* PT4.Abs.Ed d ≃ₗᵢ[ℝ] PT4.Abs.Ed d) {ν : Type}
  (S : Set (ν → ℝ)) [MulAction G ↑S] {V : Type} [Fintype V] (pm : G →* Equiv.Perm V) (X : ↑S → V → Fin d → ℝ)
  (V0 : Set V) : Prop
number of parameters: 12
fields:
  PL.N1.GCarrier.poly : ∀ (y : ↑S), PU6.IsPolytope (X y)
  PL.N1.GCarrier.reg : ∀ (a : V) (k : Fin d), PT4.G.Reg Subtype.val fun (y : { x : ν → ℝ // x ∈ S }) ↦ X y a k
  PL.N1.GCarrier.latt : ∀ (y y' : ↑S), PU6.IsCombIso (X y) (X y') (Equiv.refl V)
  PL.N1.GCarrier.equi : ∀ (g : G) (y : ↑S) (a : V), PT4.Syd.pE (X (g • y) ((pm g) a)) = (ρ g) (PT4.Syd.pE (X y a))
  PL.N1.GCarrier.inv : ∀ (g : G), ∀ a ∈ V0, (pm g) a ∈ V0
  PL.N1.GCarrier.P1 : ∀ (y : ↑S), ∀ v ∈ V0, {F : Set V | PT4Fin.IsFacet (X y) F ∧ v ∈ F}.ncard = d
  PL.N1.GCarrier.P2 : ∀ (y : ↑S), ∀ v ∈ V0, ∀ w ∈ V0, Relation.ReflTransGen (PL.N1.Edge0 (X y) V0) v w
  PL.N1.GCarrier.P3 : ∀ (y : ↑S), ∀ a ∉ V0, Module.finrank ℝ ↥(Submodule.span ℝ (PL.N1.Forms0 (X y) V0 a)) = d
  PL.N1.GCarrier.G1 : ∀ (g : G), ∀ a ∈ V0, (pm g) a = a → g = 1
  PL.N1.GCarrier.G2 : ∀ (y : ↑S) (a b c : V),
      PL.N1.Edge0 (X y) V0 a b → PL.N1.Edge0 (X y) V0 a c → b ≠ c → ∀ (g : G), ⇑(pm g) '' {a, b} ≠ {a, c}
  PL.N1.GCarrier.G3 : ∀ (y : ↑S) (a b : V),
      PL.N1.Edge0 (X y) V0 a b →
        ∀ (g : G),
          g ≠ 1 →
            ⇑(pm g) '' {a, b} = {a, b} →
              PT4.Syd.IsMirror (ρ g) ∧ ∀ (F : Set V), PT4Fin.IsFacet (X y) F → a ∈ F → b ∈ F → ⇑(pm g) '' F = F
  PL.N1.GCarrier.G4 : ∀ (y : ↑S),
      ∃ (a : V) (b : V), PL.N1.Edge0 (X y) V0 a b ∧ ∀ (g : G), ⇑(pm g) '' {a, b} = {a, b} → g = 1
constructor:
  PL.N1.GCarrier.mk {G : Type} [Group G] {d : ℕ} {ρ : G →* PT4.Abs.Ed d ≃ₗᵢ[ℝ] PT4.Abs.Ed d} {ν : Type}
    {S : Set (ν → ℝ)} [MulAction G ↑S] {V : Type} [Fintype V] {pm : G →* Equiv.Perm V} {X : ↑S → V → Fin d → ℝ}
    {V0 : Set V} (poly : ∀ (y : ↑S), PU6.IsPolytope (X y))
    (reg : ∀ (a : V) (k : Fin d), PT4.G.Reg Subtype.val fun (y : { x : ν → ℝ // x ∈ S }) ↦ X y a k)
    (latt : ∀ (y y' : ↑S), PU6.IsCombIso (X y) (X y') (Equiv.refl V))
    (equi : ∀ (g : G) (y : ↑S) (a : V), PT4.Syd.pE (X (g • y) ((pm g) a)) = (ρ g) (PT4.Syd.pE (X y a)))
    (inv : ∀ (g : G), ∀ a ∈ V0, (pm g) a ∈ V0)
    (P1 : ∀ (y : ↑S), ∀ v ∈ V0, {F : Set V | PT4Fin.IsFacet (X y) F ∧ v ∈ F}.ncard = d)
    (P2 : ∀ (y : ↑S), ∀ v ∈ V0, ∀ w ∈ V0, Relation.ReflTransGen (PL.N1.Edge0 (X y) V0) v w)
    (P3 : ∀ (y : ↑S), ∀ a ∉ V0, Module.finrank ℝ ↥(Submodule.span ℝ (PL.N1.Forms0 (X y) V0 a)) = d)
    (G1 : ∀ (g : G), ∀ a ∈ V0, (pm g) a = a → g = 1)
    (G2 :
      ∀ (y : ↑S) (a b c : V),
        PL.N1.Edge0 (X y) V0 a b → PL.N1.Edge0 (X y) V0 a c → b ≠ c → ∀ (g : G), ⇑(pm g) '' {a, b} ≠ {a, c})
    (G3 :
      ∀ (y : ↑S) (a b : V),
        PL.N1.Edge0 (X y) V0 a b →
          ∀ (g : G),
            g ≠ 1 →
              ⇑(pm g) '' {a, b} = {a, b} →
                PT4.Syd.IsMirror (ρ g) ∧ ∀ (F : Set V), PT4Fin.IsFacet (X y) F → a ∈ F → b ∈ F → ⇑(pm g) '' F = F)
    (G4 : ∀ (y : ↑S), ∃ (a : V) (b : V), PL.N1.Edge0 (X y) V0 a b ∧ ∀ (g : G), ⇑(pm g) '' {a, b} = {a, b} → g = 1) :
    PL.N1.GCarrier ρ S pm X V0
```

Uses: [`PT4Fin.IsFacet`](#def-pt4fin-isfacet), [`PT4.Abs.Ed`](#def-pt4-abs-ed), [`PU6.IsCombIso`](#def-pu6-iscombiso), [`PL.N1.Edge0`](#def-pl-n1-edge0), [`PT4.Syd.IsMirror`](#def-pt4-syd-ismirror), [`PL.N1.Forms0`](#def-pl-n1-forms0), [`PT4Fin.Eh`](#def-pt4fin-eh), [`PT4.G.Reg`](#def-pt4-g-reg), [`PT4.Syd.pE`](#def-pt4-syd-pe), [`PU6.IsPolytope`](#def-pu6-ispolytope).

### File `Library/NamelessSpaces/HostOwn.lean`

<a id="def-pt4-fdm-w-big-fservedo"></a>
**`PT4.Fdm.W.Big.FServedO`** (line 45). `FServedS` WITH ONE MORE CLAUSE: SOURCE. the facets of the host given by -h_v and by p in I_v belong to points at which all sides and all cube forms are positive.

```lean
def PT4.Fdm.W.Big.FServedO : {r : ℕ} →
  {s : Type} →
    (E H : Finset (MvPolynomial s ℚ)) →
      {I : Type} →
        [Fintype I] →
          (↑(PT4.Ari.Basic E H) → PT4.Dm.EV (r + 5)) → (↑(PT4.Ari.Basic E H) → I → PT4.Dm.EV (r + 5)) → Prop :=
fun {r : ℕ} {s : Type} (E H : Finset (MvPolynomial s ℚ)) {I : Type} [Fintype I]
    (h : ↑(PT4.Ari.Basic E H) → PT4.Dm.EV (r + 5)) (p : ↑(PT4.Ari.Basic E H) → I → PT4.Dm.EV (r + 5)) ↦
  ∃ (KU : Type) (_ : Finite KU) (D : PT4.Fdm.W.Big.Shape r (↑(PT4.Ari.Basic E H)) KU) (Γ :
    ↑(PT4.Ari.Basic E H) → PT4.Dim.FF r ≃ₗ[ℝ] PT4.Dm.EV (r + 5)),
    D.Ok ∧
      PT4.Fdm.W.Big.RegMap E H Γ ∧
        ∀ (N1 M1 : ℕ),
          D.L ≤ N1 →
            D.L ≤ M1 →
              ∃ (x : Fintype (PT4.Dim.Ix (D.n N1) (PT4.Arith.mm M1) (D.Cp N1 M1) r KU)),
                N1 < Fintype.card (PT4.Dim.Ix (D.n N1) (PT4.Arith.mm M1) (D.Cp N1 M1) r KU) ∧
                  (∀ (y : ↑(PT4.Ari.Basic E H)) (u : PT4.Dim.Ix (D.n N1) (PT4.Arith.mm M1) (D.Cp N1 M1) r KU),
                      (h y ⬝ᵥ (Γ y) (D.lst N1 M1 y u) = 0 ∨ ∃ (e : I), p y e ⬝ᵥ (Γ y) (D.lst N1 M1 y u) = 0) →
                        ∃ (k : KU), u = PT4.Dim.Ix.l k) ∧
                    PT4.Fdm.W.Big.Hosts E H h p
                      fun (y : ↑(PT4.Ari.Basic E H)) (u : PT4.Dim.Ix (D.n N1) (PT4.Arith.mm M1) (D.Cp N1 M1) r KU) ↦
                      (Γ y) (D.lst N1 M1 y u)
```

Uses: [`PT4.Ari.Basic`](#def-pt4-ari-basic), [`PT4.Dim.F5`](#def-pt4-dim-f5), [`PT4.Fdm.W.Big.Shape`](#def-pt4-fdm-w-big-shape), [`PT4.Arith.mm`](#def-pt4-arith-mm), [`PT4.Fdm.W.Big.RegMap`](#def-pt4-fdm-w-big-regmap), [`PT4.Fdm.W.Big.Hosts`](#def-pt4-fdm-w-big-hosts), [`PT4.Fdm.W.Big.Shape.n`](#def-pt4-fdm-w-big-shape-n), [`PT4.Fdm.W.Big.Shape.lst`](#def-pt4-fdm-w-big-shape-lst), [`PT4.Dm.EV`](#def-pt4-dm-ev), [`PT4.Dim.FF`](#def-pt4-dim-ff), [`PT4.Dim.Ix`](#def-pt4-dim-ix), [`PT4.Fdm.W.Big.Shape.Ok`](#def-pt4-fdm-w-big-shape-ok), [`PT4.Fdm.W.Big.Shape.Cp`](#def-pt4-fdm-w-big-shape-cp).

### File `Library/NamelessSpaces/HostStrong.lean`

<a id="def-pt4-fdm-w-big-hosts"></a>
**`PT4.Fdm.W.Big.Hosts`** (line 47). THE VECTORS x y u ARE VERTEX VECTORS OF HOSTS for the family of stars (h y; p y): (H1) the x y u are the vertex vectors of the cone over a polytope whose facets are given by -h y, the p y e and further forms f y σ, with one table Z for all y, and they are regular in y; (H2) the f y σ are non-negative on {h y = 0, p y e ≥ 0}, and a vertex on h y = 0 is known from its facets p y e; (H3) the lock: the facets f σ alone force the vectors to be those of one y, up to a linear bijection and positive factors, and the coordinates of y are in the field of the vectors.

```lean
def PT4.Fdm.W.Big.Hosts : {m : ℕ} →
  {s : Type} →
    (E H : Finset (MvPolynomial s ℚ)) →
      {I U : Type} →
        [Fintype I] →
          [Fintype U] →
            (↑(PT4.Ari.Basic E H) → PT4.Dm.EV m) →
              (↑(PT4.Ari.Basic E H) → I → PT4.Dm.EV m) → (↑(PT4.Ari.Basic E H) → U → PT4.Dm.EV m) → Prop :=
fun {m : ℕ} {s : Type} (E H : Finset (MvPolynomial s ℚ)) {I U : Type} [Fintype I] [Fintype U]
    (h : ↑(PT4.Ari.Basic E H) → PT4.Dm.EV m) (p : ↑(PT4.Ari.Basic E H) → I → PT4.Dm.EV m)
    (x : ↑(PT4.Ari.Basic E H) → U → PT4.Dm.EV m) ↦
  (∀ (u : U) (a : Fin m), PT4.Fp.Reg E H fun (y : ↑(PT4.Ari.Basic E H)) ↦ x y u a) ∧
    ∃ (S : Type) (x_1 : Fintype S) (f : ↑(PT4.Ari.Basic E H) → S → PT4.Dm.EV m) (Z : Option I ⊕ S → U → Prop),
      (∀ (y : ↑(PT4.Ari.Basic E H)), PT4.Dm.Pol (x y) (PT4.Dm.fct (h y) (p y) (f y))) ∧
        (∀ (y : ↑(PT4.Ari.Basic E H)) (g : Option I ⊕ S) (u : U), PT4.Dm.fct (h y) (p y) (f y) g ⬝ᵥ x y u = 0 ↔ Z g u) ∧
          (∀ (y : ↑(PT4.Ari.Basic E H)) (z : Fin m → ℝ),
              h y ⬝ᵥ z = 0 → (∀ (e : I), 0 ≤ p y e ⬝ᵥ z) → ∀ (σ : S), 0 ≤ f y σ ⬝ᵥ z) ∧
            (∀ (u u' : U),
                Z (Sum.inl none) u → (∀ (e : I), Z (Sum.inl (some e)) u → Z (Sum.inl (some e)) u') → u' = u) ∧
              ∀ (w : U → PT4.Dm.EV m) (t : S → PT4.Dm.EV m),
                (∀ (σ : S) (u : U), 0 ≤ t σ ⬝ᵥ w u ∧ (t σ ⬝ᵥ w u = 0 ↔ Z (Sum.inr σ) u)) →
                  ∃ (y : ↑(PT4.Ari.Basic E H)) (Ψ : PT4.Dm.EV m ≃ₗ[ℝ] PT4.Dm.EV m) (c : U → ℝ),
                    (∀ (u : U), 0 < c u ∧ w u = c u • Ψ (x y u)) ∧
                      ∀ (L : Subfield ℝ), (∀ (u : U) (a : Fin m), w u a ∈ L) → ∀ (i : s), ↑y i ∈ L
```

Uses: [`PT4.Ari.Basic`](#def-pt4-ari-basic), [`PT4.Fp.Reg`](#def-pt4-fp-reg), [`PT4.Dm.EV`](#def-pt4-dm-ev), [`PT4.Dm.Pol`](#def-pt4-dm-pol), [`PT4.Dm.fct`](#def-pt4-dm-fct).

<a id="def-pt4-fdm-w-big-regmap"></a>
**`PT4.Fdm.W.Big.RegMap`** (line 57). A family of linear maps with regular coefficients.

```lean
def PT4.Fdm.W.Big.RegMap : {r : ℕ} →
  {s : Type} →
    (E H : Finset (MvPolynomial s ℚ)) → (↑(PT4.Ari.Basic E H) → PT4.Dim.FF r ≃ₗ[ℝ] PT4.Dm.EV (r + 5)) → Prop :=
fun {r : ℕ} {s : Type} (E H : Finset (MvPolynomial s ℚ))
    (Γ : ↑(PT4.Ari.Basic E H) → PT4.Dim.FF r ≃ₗ[ℝ] PT4.Dm.EV (r + 5)) ↦
  (∀ (i : Fin 5) (a : Fin (r + 5)), PT4.Fp.Reg E H fun (y : ↑(PT4.Ari.Basic E H)) ↦ (Γ y) (PT4.Dm.W.cE r i) a) ∧
    ∀ (j : Fin r) (a : Fin (r + 5)), PT4.Fp.Reg E H fun (y : ↑(PT4.Ari.Basic E H)) ↦ (Γ y) (PT4.Dim.pp j) a
```

Uses: [`PT4.Ari.Basic`](#def-pt4-ari-basic), [`PT4.Dim.F5`](#def-pt4-dim-f5), [`PT4.Fp.Reg`](#def-pt4-fp-reg), [`PT4.Dm.EV`](#def-pt4-dm-ev), [`PT4.Dim.FF`](#def-pt4-dim-ff), [`PT4.Dm.W.cE`](#def-pt4-dm-w-ce), [`PT4.Dim.pp`](#def-pt4-dim-pp).

### File `Library/NamelessSpaces/NamelessIntro.lean`

<a id="def-pl-n1-clsact"></a>
**`PL.N1.clsAct`** (line 36). The action of Aut(P) on the classes: (σ w)_(σ a) = w_a.

```lean
@[instance_reducible] def PL.N1.clsAct : {V : Type} →
  {d : ℕ} → (v : V → Fin d → ℝ) → MulAction (↥(PT4.Grp.combAut v)) (PT4.G.Cls v) :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  { smul := fun (σ : ↥(PT4.Grp.combAut v)) ↦ Quotient.map' (PT4.Cor.rn σ) (PL.N1.clsAct._proof_2 v σ),
    mul_smul := PL.N1.clsAct._proof_3 v, one_smul := PL.N1.clsAct._proof_4 v }
```

Uses: [`PT4.Cor.rn`](#def-pt4-cor-rn), [`PT4.Grp.combAut`](#def-pt4-grp-combaut), [`PT4.G.Real`](#def-pt4-g-real), [`PT4.G.setoid`](#def-pt4-g-setoid), [`PT4.G.Cls`](#def-pt4-g-cls).

<a id="def-pl-n1-tmrel"></a>
**`PL.N1.TmRel`** (line 110). T_m: m copies of [0,1) with the points 0 identified, with the quotient topology.

```lean
def PL.N1.TmRel : (m : ℕ) → Fin m × ↑(Set.Ico 0 1) → Fin m × ↑(Set.Ico 0 1) → Prop :=
fun (m : ℕ) (p q : Fin m × ↑(Set.Ico 0 1)) ↦ p = q ∨ ↑p.2 = 0 ∧ ↑q.2 = 0
```

<a id="def-pl-n1-tm"></a>
**`PL.N1.Tm`** (line 113). `T_m`, the star with `m` legs: `m` copies of a half-open interval with their end points identified, with the quotient topology.

```lean
@[reducible] def PL.N1.Tm : ℕ → Type :=
fun (m : ℕ) ↦ Quot (PL.N1.TmRel m)
```

Uses: [`PL.N1.TmRel`](#def-pl-n1-tmrel).

<a id="def-pl-n1-realizes"></a>
**`PL.N1.Realizes`** (line 294). A finite group of isometries, its action on S and the clauses (i), (ii) of Theorem D for the polytope v, the isomorphism s, the homeomorphism Θ and the realizations W.

```lean
structure PL.N1.Realizes {G : Type} [Group G] {d : ℕ} (ρ : G →* PT4.Abs.Ed d ≃ₗᵢ[ℝ] PT4.Abs.Ed d) {S : Type}
  [TopologicalSpace S] [MulAction G S] {V : Type} (v : V → Fin d → ℝ) (s : G ≃* ↥(PT4.Grp.combAut v))
  (Θ : PT4.G.Cls v ≃ₜ S) (W : S → PT4.G.Real v) : Prop
number of parameters: 12
fields:
  PL.N1.Realizes.cont : Continuous W
  PL.N1.Realizes.cls : ∀ (y : S), PT4.G.cl (W y) = Θ.symm y
  PL.N1.Realizes.equi : ∀ (g : G) (c : PT4.G.Cls v), Θ (s g • c) = g • Θ c
  PL.N1.Realizes.geo : ∀ (g : G) (y : S) (a : V), (ρ g) (PT4.Syd.pE (↑(W y) a)) = PT4.Syd.pE (↑(W (g • y)) (↑(s g) a))
constructor:
  PL.N1.Realizes.mk {G : Type} [Group G] {d : ℕ} {ρ : G →* PT4.Abs.Ed d ≃ₗᵢ[ℝ] PT4.Abs.Ed d} {S : Type}
    [TopologicalSpace S] [MulAction G S] {V : Type} {v : V → Fin d → ℝ} {s : G ≃* ↥(PT4.Grp.combAut v)}
    {Θ : PT4.G.Cls v ≃ₜ S} {W : S → PT4.G.Real v} (cont : Continuous W) (cls : ∀ (y : S), PT4.G.cl (W y) = Θ.symm y)
    (equi : ∀ (g : G) (c : PT4.G.Cls v), Θ (s g • c) = g • Θ c)
    (geo : ∀ (g : G) (y : S) (a : V), (ρ g) (PT4.Syd.pE (↑(W y) a)) = PT4.Syd.pE (↑(W (g • y)) (↑(s g) a))) :
    PL.N1.Realizes ρ v s Θ W
```

Uses: [`PT4.Grp.combAut`](#def-pt4-grp-combaut), [`PT4.Abs.Ed`](#def-pt4-abs-ed), [`PU6.IsCombIso`](#def-pu6-iscombiso), [`PT4.G.Real`](#def-pt4-g-real), [`PT4.G.instTopologicalSpaceCls`](#def-pt4-g-insttopologicalspacecls), [`PT4.G.Cls`](#def-pt4-g-cls), [`PT4.G.cl`](#def-pt4-g-cl), [`PL.N1.clsAct`](#def-pl-n1-clsact), [`PT4.G.instTopologicalSpaceReal`](#def-pt4-g-insttopologicalspacereal), [`PT4.Syd.pE`](#def-pt4-syd-pe), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-pl-n1-isaffinereflection"></a>
**`PL.N1.IsAffineReflection`** (line 405). An affine map T ≠ 1 with T T = 1 that fixes each point of a hyperplane.

```lean
def PL.N1.IsAffineReflection : {d : ℕ} → ((Fin d → ℝ) →ᵃ[ℝ] Fin d → ℝ) → Prop :=
fun {d : ℕ} (T : (Fin d → ℝ) →ᵃ[ℝ] Fin d → ℝ) ↦
  T ≠ AffineMap.id ℝ (Fin d → ℝ) ∧
    (∀ (x : Fin d → ℝ), T (T x) = x) ∧
      ∃ (b : ℝ) (a : Fin d → ℝ), a ≠ 0 ∧ ∀ (x : Fin d → ℝ), b + ∑ k : Fin d, a k * x k = 0 → T x = x
```

### File `Library/NamelessSpaces/NeedNoref.lean`

<a id="def-pl-n2-noref-flipi"></a>
**`PL.N2.NoRef.flipI`** (line 248). The change of the sign of the coordinate `i` as an isometry.

```lean
def PL.N2.NoRef.flipI : {d : ℕ} → Fin d → PT4.Abs.Ed d ≃ₗᵢ[ℝ] PT4.Abs.Ed d :=
fun {d : ℕ} (i : Fin d) ↦
  LinearIsometryEquiv.piLpCongrRight 2 fun (j : Fin d) ↦
    if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
```

Uses: [`PT4.Abs.Ed`](#def-pt4-abs-ed).

<a id="def-pl-n2-noref-groupfacesnoref"></a>
**`PL.N2.NoRef.GroupFacesNoRef`** (line 291). Theorem D in the dimension `d` WITHOUT the condition (1.1): the `PT4.Gf.GroupFaces d`, word for word, with the hypothesis `NoFix ρ S` deleted.

```lean
def PL.N2.NoRef.GroupFacesNoRef : ℕ → Prop :=
fun (d : ℕ) ↦
  ∀ (G : Type) [inst : Group G] [Finite G] (ρ : G →* PT4.Abs.Ed d ≃ₗᵢ[ℝ] PT4.Abs.Ed d),
    Function.Injective ⇑ρ →
      ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [inst_3 : MulAction G ↑S],
        PT4.G.Basic S →
          S.Nonempty →
            (∀ (g : G), PT4.Equi.BasicMap fun (y : ↑S) ↦ ↑(g • y)) →
              ∀ (J : Type) [Finite J] [inst_5 : MulAction G J],
                (∀ (h : G) (j : J), h • j = j → h = 1) →
                  ∀ (I : J → Type) [∀ (j : J), Finite (I j)] (r : J → ℕ) (g : (j : J) → I j → Fin (r j) → ℝ),
                    (∀ (j : J), r j < d) →
                      (∀ (j : J), PU6.IsPolytope (g j)) →
                        ∀ (F : (j : J) → ↑S → PT4.G.Real (g j)),
                          (∀ (j : J) (i : I j) (a : Fin (r j)),
                              PT4.G.Reg Subtype.val fun (y : { x : ν → ℝ // x ∈ S }) ↦ ↑(F j y) i a) →
                            ∀ (hI : ∀ (h : G) (j : J), I (h • j) = I j) (hr : ∀ (h : G) (j : J), r (h • j) = r j),
                              (∀ (h : G) (j : J) (i : I (h • j)) (a : Fin (r (h • j))),
                                  g (h • j) i a = g j (cast (hI h j) i) (Fin.cast (hr h j) a)) →
                                (∀ (h : G) (j : J) (y : ↑S) (i : I (h • j)) (a : Fin (r (h • j))),
                                    ↑(F (h • j) (h • y)) i a = ↑(F j y) (cast (hI h j) i) (Fin.cast (hr h j) a)) →
                                  ∀ (N : ℕ),
                                    ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* ↥(PT4.Grp.combAut v)) (Θ
                                      : PT4.G.Cls v ≃ₜ ↑S) (e : (j : J) → I j → V),
                                      N < Fintype.card V ∧
                                        PU6.IsPolytope v ∧
                                          (∀ (g : G) (w w' : PT4.G.Real v),
                                              (∀ (a : V), ↑w' (↑(s g) a) = ↑w a) →
                                                Θ (PT4.G.cl w') = g • Θ (PT4.G.cl w)) ∧
                                            PT4.Syd.Geo ρ (↑S) v (fun (g : G) ↦ ↑(s g)) Θ ∧
                                              PT4.G.Apart e ∧
                                                (∀ (h : G) (j : J) (i : I (h • j)),
                                                    e (h • j) i = ↑(s h) (e j (cast (hI h j) i))) ∧
                                                  ∀ (w : PT4.G.Real v) (j : J),
                                                    PT4.G.FaceAs (↑(F j (Θ (PT4.G.cl w)))) (↑w) (e j)
```

Uses: [`PT4.Grp.combAut`](#def-pt4-grp-combaut), [`PT4.Equi.BasicMap`](#def-pt4-equi-basicmap), [`PT4.G.Apart`](#def-pt4-g-apart), [`PT4.Abs.Ed`](#def-pt4-abs-ed), [`PU6.IsCombIso`](#def-pu6-iscombiso), [`PT4.G.Real`](#def-pt4-g-real), [`PT4.G.FaceAs`](#def-pt4-g-faceas), [`PT4.G.instTopologicalSpaceCls`](#def-pt4-g-insttopologicalspacecls), [`PT4.G.Cls`](#def-pt4-g-cls), [`PT4.G.cl`](#def-pt4-g-cl), [`PT4.Syd.Geo`](#def-pt4-syd-geo), [`PT4.G.Reg`](#def-pt4-g-reg), [`PT4.G.Basic`](#def-pt4-g-basic), [`PU6.IsPolytope`](#def-pu6-ispolytope).

### File `Library/NamelessSpaces/SetupExists.lean`

<a id="def-pl-n2-isom"></a>
**`PL.N2.isoM`** (line 59). The matrices as isometries of the Euclidean space.

```lean
def PL.N2.isoM : {m : ℕ} →
  {G : Type} →
    [inst : Group G] →
      (G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)) → G →* PT4.Abs.Ed (m + 1) ≃ₗᵢ[ℝ] PT4.Abs.Ed (m + 1) :=
fun {m : ℕ} {G : Type} [Group G] (ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)) ↦
  {
    toFun := fun (g : G) ↦
      { toFun := fun (x : PT4.Abs.Ed (m + 1)) ↦ PT4.Syd.pE ((↑(ρ g)).mulVec x.ofLp),
        map_add' := PL.N2.isoM._proof_1 ρ g, map_smul' := PL.N2.isoM._proof_2 ρ g,
        invFun := fun (x : PT4.Abs.Ed (m + 1)) ↦ PT4.Syd.pE ((↑(ρ g⁻¹)).mulVec x.ofLp),
        left_inv := PL.N2.isoM._proof_3 ρ g, right_inv := PL.N2.isoM._proof_4 ρ g,
        norm_map' := PL.N2.isoM._proof_5 ρ g },
    map_one' := PL.N2.isoM._proof_11 ρ, map_mul' := PL.N2.isoM._proof_17 ρ }
```

Uses: [`PT4.Abs.Ed`](#def-pt4-abs-ed), [`PT4.Syd.pE`](#def-pt4-syd-pe).

### File `Library/NamelessSpaces/StarOwn.lean`

<a id="def-pl-n2-st-fservedx"></a>
**`PL.N2.St.FServedX`** (line 46). Hosts in the strong sense, for families of stars in `ℝ^m`, `m = r + 5`.

```lean
def PL.N2.St.FServedX : {m : ℕ} →
  {s : Type} →
    (E H : Finset (MvPolynomial s ℚ)) →
      {I : Type} →
        [Fintype I] → (↑(PT4.Ari.Basic E H) → PT4.Dm.EV m) → (↑(PT4.Ari.Basic E H) → I → PT4.Dm.EV m) → Prop :=
fun {m : ℕ} {s : Type} (E H : Finset (MvPolynomial s ℚ)) {I : Type} [Fintype I] (h : ↑(PT4.Ari.Basic E H) → PT4.Dm.EV m)
    (p : ↑(PT4.Ari.Basic E H) → I → PT4.Dm.EV m) ↦
  ∃ (r : ℕ) (e : r + 5 = m),
    PT4.Fdm.W.Big.FServedO E H (fun (y : ↑(PT4.Ari.Basic E H)) (a : Fin (r + 5)) ↦ h y (Fin.cast e a))
      fun (y : ↑(PT4.Ari.Basic E H)) (i : I) (a : Fin (r + 5)) ↦ p y i (Fin.cast e a)
```

Uses: [`PT4.Ari.Basic`](#def-pt4-ari-basic), [`PT4.Dm.EV`](#def-pt4-dm-ev), [`PT4.Fdm.W.Big.FServedO`](#def-pt4-fdm-w-big-fservedo).

### File `Library/NamelessSpaces/StepExact.lean`

<a id="def-pl-n2-ex-host-u-ctoridx"></a>
**`PL.N2.Ex.Host.U.ctorIdx`** (line None). The number of the kind of a vertex name of the host (0 to 4: side of `A`, side of `B`, cube form, cap, cap with cube coordinates). Lean makes this function by itself.

```lean
protected def PL.N2.Ex.Host.U.ctorIdx : {r : ℕ} → {H : PL.N2.Ex.Host r} → H.U → ℕ :=
fun {r : ℕ} {H : PL.N2.Ex.Host r} (x : H.U) ↦
  PL.N2.Ex.Host.U.casesOn x (fun (i : Fin H.nA) ↦ 0) (fun (j : Fin H.nB) ↦ 1) (fun (i : Fin r) (t : Bool) ↦ 2)
    (fun (k : H.Kn) ↦ 3) fun (k : H.Ku) ↦ 4
```

Uses: [`PL.N2.Ex.Host.nA`](#def-pl-n2-ex-host-na), [`PL.N2.Ex.Host`](#def-pl-n2-ex-host), [`PL.N2.Ex.Host.nB`](#def-pl-n2-ex-host-nb), [`PL.N2.Ex.Host.U`](#def-pl-n2-ex-host-u).

<a id="def-pl-n2-ex-pl"></a>
**`PL.N2.Ex.Pl`** (line 48). The plane pair `ℝ² × ℝ²` and `ℝ² × ℝ² × ℝ^r`.

```lean
@[reducible] def PL.N2.Ex.Pl : Type :=
(ℝ × ℝ) × ℝ × ℝ
```

<a id="def-pl-n2-ex-pt"></a>
**`PL.N2.Ex.Pt`** (line 51). The space `ℝ² × ℝ² × ℝ^r`.

```lean
@[reducible] def PL.N2.Ex.Pt : ℕ → Type :=
fun (r : ℕ) ↦ PL.N2.Ex.Pl × (Fin r → ℝ)
```

Uses: [`PL.N2.Ex.Pl`](#def-pl-n2-ex-pl).

<a id="def-pl-n2-ex-host"></a>
**`PL.N2.Ex.Host`** (line 53). The data of a large host (Section "The large hosts"): `N = N_* = N₁ = M₁`; the columns `xs`, in their order: the integers `0..N+100` and `f ≥ 1` non-integers less than `N - 5`; the rows `0..N+100`;.

```lean
structure PL.N2.Ex.Host (r : ℕ) : Type 1
number of parameters: 1
fields:
  PL.N2.Ex.Host.N : ℕ
  PL.N2.Ex.Host.f : ℕ
  PL.N2.Ex.Host.f1 : 1 ≤ self.f
  PL.N2.Ex.Host.xs : Fin (self.N + 101 + self.f) → ℝ
  PL.N2.Ex.Host.mono : StrictMono self.xs
  PL.N2.Ex.Host.int : ∀ k ≤ self.N + 100, ∃ (i : Fin (self.N + 101 + self.f)), self.xs i = ↑k
  PL.N2.Ex.Host.non : ∀ (i : Fin (self.N + 101 + self.f)),
      (∃ k ≤ self.N + 100, self.xs i = ↑k) ∨ self.xs i < ↑self.N - 5
  PL.N2.Ex.Host.Kn : Type
  PL.N2.Ex.Host.fKn : Fintype self.Kn
  PL.N2.Ex.Host.Ku : Type
  PL.N2.Ex.Host.fKu : Fintype self.Ku
  PL.N2.Ex.Host.capn : self.Kn → PL.N2.Ex.Pl →ᵃ[ℝ] ℝ
  PL.N2.Ex.Host.capu : self.Ku → PL.N2.Ex.Pt r →ᵃ[ℝ] ℝ
constructor:
  PL.N2.Ex.Host.mk {r : ℕ} (N f : ℕ) (f1 : 1 ≤ f) (xs : Fin (N + 101 + f) → ℝ) (mono : StrictMono xs)
    (int : ∀ k ≤ N + 100, ∃ (i : Fin (N + 101 + f)), xs i = ↑k)
    (non : ∀ (i : Fin (N + 101 + f)), (∃ k ≤ N + 100, xs i = ↑k) ∨ xs i < ↑N - 5) (Kn : Type) [fKn : Fintype Kn]
    (Ku : Type) [fKu : Fintype Ku] (capn : Kn → PL.N2.Ex.Pl →ᵃ[ℝ] ℝ) (capu : Ku → PL.N2.Ex.Pt r →ᵃ[ℝ] ℝ) :
    PL.N2.Ex.Host r
```

Uses: [`PL.N2.Ex.Pl`](#def-pl-n2-ex-pl), [`PL.N2.Ex.Pt`](#def-pl-n2-ex-pt).

<a id="def-pl-n2-ex-host-na"></a>
**`PL.N2.Ex.Host.nA`** (line 79). The numbers of the columns and of the rows.

```lean
@[reducible] def PL.N2.Ex.Host.nA : {r : ℕ} → PL.N2.Ex.Host r → ℕ :=
fun {r : ℕ} (H : PL.N2.Ex.Host r) ↦ H.N + 101 + H.f
```

Uses: [`PL.N2.Ex.Host`](#def-pl-n2-ex-host).

<a id="def-pl-n2-ex-host-nb"></a>
**`PL.N2.Ex.Host.nB`** (line 82). The number `N + 101` of the rows of the host.

```lean
@[reducible] def PL.N2.Ex.Host.nB : {r : ℕ} → PL.N2.Ex.Host r → ℕ :=
fun {r : ℕ} (H : PL.N2.Ex.Host r) ↦ H.N + 101
```

Uses: [`PL.N2.Ex.Host`](#def-pl-n2-ex-host).

<a id="def-pl-n2-ex-host-zs"></a>
**`PL.N2.Ex.Host.zs`** (line 84). The rows.

```lean
def PL.N2.Ex.Host.zs : {r : ℕ} → (H : PL.N2.Ex.Host r) → Fin H.nB → ℝ :=
fun {r : ℕ} (H : PL.N2.Ex.Host r) (j : Fin H.nB) ↦ ↑↑j
```

Uses: [`PL.N2.Ex.Host`](#def-pl-n2-ex-host), [`PL.N2.Ex.Host.nB`](#def-pl-n2-ex-host-nb).

<a id="def-pl-n2-ex-host-u"></a>
**`PL.N2.Ex.Host.U`** (line 87). The names of the vertices of the host: the sides of `A`, the sides of `B`, the cube forms `s_i` (`true`) and `1 - s_i` (`false`), the caps.

```lean
inductive PL.N2.Ex.Host.U : {r : ℕ} → PL.N2.Ex.Host r → Type
number of parameters: 2
constructors:
PL.N2.Ex.Host.U.a : {r : ℕ} → {H : PL.N2.Ex.Host r} → Fin H.nA → H.U
PL.N2.Ex.Host.U.b : {r : ℕ} → {H : PL.N2.Ex.Host r} → Fin H.nB → H.U
PL.N2.Ex.Host.U.c : {r : ℕ} → {H : PL.N2.Ex.Host r} → Fin r → Bool → H.U
PL.N2.Ex.Host.U.k : {r : ℕ} → {H : PL.N2.Ex.Host r} → H.Kn → H.U
PL.N2.Ex.Host.U.u : {r : ℕ} → {H : PL.N2.Ex.Host r} → H.Ku → H.U
```

Uses: [`PL.N2.Ex.Host.nA`](#def-pl-n2-ex-host-na), [`PL.N2.Ex.Host`](#def-pl-n2-ex-host), [`PL.N2.Ex.Host.nB`](#def-pl-n2-ex-host-nb).

<a id="def-pl-n2-ex-host-fn"></a>
**`PL.N2.Ex.Host.fn`** (line 95). The vertices of the host as functions on `ℝ² × ℝ² × ℝ^r`.

```lean
def PL.N2.Ex.Host.fn : {r : ℕ} → (H : PL.N2.Ex.Host r) → H.U → PL.N2.Ex.Pt r → ℝ :=
fun {r : ℕ} (H : PL.N2.Ex.Host r) (x : H.U) (x_1 : PL.N2.Ex.Pt r) ↦
  match x, x_1 with
  | PL.N2.Ex.Host.U.a i, q => PL.N2.Ex.sd H.xs i q.1.1
  | PL.N2.Ex.Host.U.b j, q => PL.N2.Ex.sd H.zs j q.1.2
  | PL.N2.Ex.Host.U.c i true, q => q.2 i
  | PL.N2.Ex.Host.U.c i false, q => 1 - q.2 i
  | PL.N2.Ex.Host.U.k k, q => (H.capn k) q.1
  | PL.N2.Ex.Host.U.u k, q => (H.capu k) q
```

Uses: [`PL.N2.Ex.Host.nA`](#def-pl-n2-ex-host-na), [`PL.N2.Ex.Host`](#def-pl-n2-ex-host), [`PL.N2.Ex.Pl`](#def-pl-n2-ex-pl), [`PL.N2.Ex.sd`](#def-pl-n2-ex-sd), [`PL.N2.Ex.Pt`](#def-pl-n2-ex-pt), [`PL.N2.Ex.Host.nB`](#def-pl-n2-ex-host-nb), [`PL.N2.Ex.Host.zs`](#def-pl-n2-ex-host-zs), [`PL.N2.Ex.Host.U`](#def-pl-n2-ex-host-u).

<a id="def-pl-n2-ex-host-q"></a>
**`PL.N2.Ex.Host.Q`** (line 104). The polytope `Q = {q ∈ A × B × [0,1]^r : all caps are ≥ 0 at q}`.

```lean
def PL.N2.Ex.Host.Q : {r : ℕ} → PL.N2.Ex.Host r → Set (PL.N2.Ex.Pt r) :=
fun {r : ℕ} (H : PL.N2.Ex.Host r) ↦ {q : PL.N2.Ex.Pt r | ∀ (u : H.U), 0 ≤ H.fn u q}
```

Uses: [`PL.N2.Ex.Host.fn`](#def-pl-n2-ex-host-fn), [`PL.N2.Ex.Host`](#def-pl-n2-ex-host), [`PL.N2.Ex.Pt`](#def-pl-n2-ex-pt), [`PL.N2.Ex.Host.U`](#def-pl-n2-ex-host-u).

<a id="def-pl-n2-ex-host-ex"></a>
**`PL.N2.Ex.Host.Ex`** (line 107). The vertices of `Q`.

```lean
def PL.N2.Ex.Host.Ex : {r : ℕ} → PL.N2.Ex.Host r → Set (PL.N2.Ex.Pt r) :=
fun {r : ℕ} (H : PL.N2.Ex.Host r) ↦ Set.extremePoints ℝ H.Q
```

Uses: [`PL.N2.Ex.Host`](#def-pl-n2-ex-host), [`PL.N2.Ex.Host.Q`](#def-pl-n2-ex-host-q), [`PL.N2.Ex.Pl`](#def-pl-n2-ex-pl), [`PL.N2.Ex.Pt`](#def-pl-n2-ex-pt).

<a id="def-pl-n2-ex-host-q-prime"></a>
**`PL.N2.Ex.Host.Q'`** (line 110). The polytope `{p ∈ A × B : all frame caps and arithmetic caps are ≥ 0}` and its vertices.

```lean
def PL.N2.Ex.Host.Q' : {r : ℕ} → PL.N2.Ex.Host r → Set PL.N2.Ex.Pl :=
fun {r : ℕ} (H : PL.N2.Ex.Host r) ↦
  {p : PL.N2.Ex.Pl |
    (∀ (i : Fin (H.N + 101 + H.f)), 0 ≤ PL.N2.Ex.sd H.xs i p.1) ∧
      (∀ (j : Fin H.nB), 0 ≤ PL.N2.Ex.sd H.zs j p.2) ∧ ∀ (k : H.Kn), 0 ≤ (H.capn k) p}
```

Uses: [`PL.N2.Ex.Host`](#def-pl-n2-ex-host), [`PL.N2.Ex.Pl`](#def-pl-n2-ex-pl), [`PL.N2.Ex.sd`](#def-pl-n2-ex-sd), [`PL.N2.Ex.Host.nB`](#def-pl-n2-ex-host-nb), [`PL.N2.Ex.Host.zs`](#def-pl-n2-ex-host-zs).

<a id="def-pl-n2-ex-host-ex-prime"></a>
**`PL.N2.Ex.Host.Ex'`** (line 113). The vertices of the polytope `Q'`.

```lean
def PL.N2.Ex.Host.Ex' : {r : ℕ} → PL.N2.Ex.Host r → Set PL.N2.Ex.Pl :=
fun {r : ℕ} (H : PL.N2.Ex.Host r) ↦ Set.extremePoints ℝ H.Q'
```

Uses: [`PL.N2.Ex.Host`](#def-pl-n2-ex-host), [`PL.N2.Ex.Pl`](#def-pl-n2-ex-pl), [`PL.N2.Ex.Host.Q'`](#def-pl-n2-ex-host-q-prime).

<a id="def-pl-n2-ex-host-zer"></a>
**`PL.N2.Ex.Host.zer`** (line 115). The facet of the host that belongs to the vertex `q` of `Q`: the vertices of the host that are 0 at `q`.

```lean
def PL.N2.Ex.Host.zer : {r : ℕ} → (H : PL.N2.Ex.Host r) → PL.N2.Ex.Pt r → Set H.U :=
fun {r : ℕ} (H : PL.N2.Ex.Host r) (q : PL.N2.Ex.Pt r) ↦ {u : H.U | H.fn u q = 0}
```

Uses: [`PL.N2.Ex.Host.fn`](#def-pl-n2-ex-host-fn), [`PL.N2.Ex.Host`](#def-pl-n2-ex-host), [`PL.N2.Ex.Pt`](#def-pl-n2-ex-pt), [`PL.N2.Ex.Host.U`](#def-pl-n2-ex-host-u).

<a id="def-pl-n2-ex-host-cell"></a>
**`PL.N2.Ex.Host.cell`** (line 118). The cell `(x, z)` as a point, and the point of the cell at the level `J`.

```lean
def PL.N2.Ex.Host.cell : {r : ℕ} → (H : PL.N2.Ex.Host r) → Fin H.nA → Fin H.nB → PL.N2.Ex.Pl :=
fun {r : ℕ} (H : PL.N2.Ex.Host r) (x : Fin H.nA) (z : Fin H.nB) ↦ (PL.N2.Ex.vt H.xs x, PL.N2.Ex.vt H.zs z)
```

Uses: [`PL.N2.Ex.Host.nA`](#def-pl-n2-ex-host-na), [`PL.N2.Ex.Host`](#def-pl-n2-ex-host), [`PL.N2.Ex.vt`](#def-pl-n2-ex-vt), [`PL.N2.Ex.Pl`](#def-pl-n2-ex-pl), [`PL.N2.Ex.Host.nB`](#def-pl-n2-ex-host-nb), [`PL.N2.Ex.Host.zs`](#def-pl-n2-ex-host-zs).

<a id="def-pl-n2-ex-host-pt"></a>
**`PL.N2.Ex.Host.pt`** (line 121). The point of the cell `(x, z)` at the level `J`: the cube coordinate `i` is `1` for `i` in `J` and `0` for the others.

```lean
def PL.N2.Ex.Host.pt : {r : ℕ} → (H : PL.N2.Ex.Host r) → Fin H.nA → Fin H.nB → Finset (Fin r) → PL.N2.Ex.Pt r :=
fun {r : ℕ} (H : PL.N2.Ex.Host r) (x : Fin H.nA) (z : Fin H.nB) (J : Finset (Fin r)) ↦
  (H.cell x z, fun (i : Fin r) ↦ if i ∈ J then 1 else 0)
```

Uses: [`PL.N2.Ex.Host.nA`](#def-pl-n2-ex-host-na), [`PL.N2.Ex.Host.cell`](#def-pl-n2-ex-host-cell), [`PL.N2.Ex.Host`](#def-pl-n2-ex-host), [`PL.N2.Ex.Pl`](#def-pl-n2-ex-pl), [`PL.N2.Ex.Pt`](#def-pl-n2-ex-pt), [`PL.N2.Ex.Host.nB`](#def-pl-n2-ex-host-nb).

<a id="def-pl-n2-ex-host-valid"></a>
**`PL.N2.Ex.Host.valid`** (line 123). `((x, z), J)` is valid.

```lean
def PL.N2.Ex.Host.valid : {r : ℕ} → (H : PL.N2.Ex.Host r) → Fin H.nA → Fin H.nB → Finset (Fin r) → Prop :=
fun {r : ℕ} (H : PL.N2.Ex.Host r) (x : Fin H.nA) (z : Fin H.nB) (J : Finset (Fin r)) ↦ H.pt x z J ∈ H.Q
```

Uses: [`PL.N2.Ex.Host.nA`](#def-pl-n2-ex-host-na), [`PL.N2.Ex.Host.pt`](#def-pl-n2-ex-host-pt), [`PL.N2.Ex.Host`](#def-pl-n2-ex-host), [`PL.N2.Ex.Host.Q`](#def-pl-n2-ex-host-q), [`PL.N2.Ex.Pt`](#def-pl-n2-ex-pt), [`PL.N2.Ex.Host.nB`](#def-pl-n2-ex-host-nb).

<a id="def-pl-n2-ex-host-emp"></a>
**`PL.N2.Ex.Host.emp`** (line 126). The cell is empty.

```lean
def PL.N2.Ex.Host.emp : {r : ℕ} → (H : PL.N2.Ex.Host r) → Fin H.nA → Fin H.nB → Prop :=
fun {r : ℕ} (H : PL.N2.Ex.Host r) (x : Fin H.nA) (z : Fin H.nB) ↦ ∀ (J : Finset (Fin r)), ¬H.valid x z J
```

Uses: [`PL.N2.Ex.Host.nA`](#def-pl-n2-ex-host-na), [`PL.N2.Ex.Host`](#def-pl-n2-ex-host), [`PL.N2.Ex.Host.valid`](#def-pl-n2-ex-host-valid), [`PL.N2.Ex.Host.nB`](#def-pl-n2-ex-host-nb).

<a id="def-pl-n2-ex-host-ea"></a>
**`PL.N2.Ex.Host.EA`** (line 129). `p` is inside the edge (side `i` of `A`) × (row `z`), or (column `x`) × (side `j` of `B`).

```lean
def PL.N2.Ex.Host.EA : {r : ℕ} → (H : PL.N2.Ex.Host r) → Fin H.nA → Fin H.nB → PL.N2.Ex.Pl → Prop :=
fun {r : ℕ} (H : PL.N2.Ex.Host r) (i : Fin H.nA) (z : Fin H.nB) (p : PL.N2.Ex.Pl) ↦
  ∃ (t : ℝ), 0 < t ∧ t < 1 ∧ p = ((1 - t) • PL.N2.Ex.vt H.xs i + t • PL.N2.Ex.vt H.xs (i + 1), PL.N2.Ex.vt H.zs z)
```

Uses: [`PL.N2.Ex.Host.nA`](#def-pl-n2-ex-host-na), [`PL.N2.Ex.Host`](#def-pl-n2-ex-host), [`PL.N2.Ex.vt`](#def-pl-n2-ex-vt), [`PL.N2.Ex.Pl`](#def-pl-n2-ex-pl), [`PL.N2.Ex.Host.nB`](#def-pl-n2-ex-host-nb), [`PL.N2.Ex.Host.zs`](#def-pl-n2-ex-host-zs).

<a id="def-pl-n2-ex-host-eb"></a>
**`PL.N2.Ex.Host.EB`** (line 132). The point `p` is inside the edge (column `x`) × (side `j` of `B`).

```lean
def PL.N2.Ex.Host.EB : {r : ℕ} → (H : PL.N2.Ex.Host r) → Fin H.nA → Fin H.nB → PL.N2.Ex.Pl → Prop :=
fun {r : ℕ} (H : PL.N2.Ex.Host r) (x : Fin H.nA) (j : Fin H.nB) (p : PL.N2.Ex.Pl) ↦
  ∃ (t : ℝ), 0 < t ∧ t < 1 ∧ p = (PL.N2.Ex.vt H.xs x, (1 - t) • PL.N2.Ex.vt H.zs j + t • PL.N2.Ex.vt H.zs (j + 1))
```

Uses: [`PL.N2.Ex.Host.nA`](#def-pl-n2-ex-host-na), [`PL.N2.Ex.Host`](#def-pl-n2-ex-host), [`PL.N2.Ex.vt`](#def-pl-n2-ex-vt), [`PL.N2.Ex.Pl`](#def-pl-n2-ex-pl), [`PL.N2.Ex.Host.nB`](#def-pl-n2-ex-host-nb), [`PL.N2.Ex.Host.zs`](#def-pl-n2-ex-host-zs).

<a id="def-pl-n2-ex-host-sideu"></a>
**`PL.N2.Ex.Host.sideU`** (line 134). The vertex is a side, a cube form.

```lean
def PL.N2.Ex.Host.sideU : {r : ℕ} → (H : PL.N2.Ex.Host r) → H.U → Prop :=
fun {r : ℕ} (H : PL.N2.Ex.Host r) (x : H.U) ↦
  match x with
  | PL.N2.Ex.Host.U.a i => True
  | PL.N2.Ex.Host.U.b j => True
  | x => False
```

Uses: [`PL.N2.Ex.Host.nA`](#def-pl-n2-ex-host-na), [`PL.N2.Ex.Host`](#def-pl-n2-ex-host), [`PL.N2.Ex.Host.nB`](#def-pl-n2-ex-host-nb), [`PL.N2.Ex.Host.U`](#def-pl-n2-ex-host-u).

<a id="def-pl-n2-ex-host-cubeu"></a>
**`PL.N2.Ex.Host.cubeU`** (line 140). The vertex name of the host is a cube form.

```lean
def PL.N2.Ex.Host.cubeU : {r : ℕ} → (H : PL.N2.Ex.Host r) → H.U → Prop :=
fun {r : ℕ} (H : PL.N2.Ex.Host r) (x : H.U) ↦
  match x with
  | PL.N2.Ex.Host.U.c i t => True
  | x => False
```

Uses: [`PL.N2.Ex.Host`](#def-pl-n2-ex-host), [`PL.N2.Ex.Host.U`](#def-pl-n2-ex-host-u).

<a id="def-pl-n2-ex-host-facts"></a>
**`PL.N2.Ex.Host.Facts`** (line 144). THE FACTS of Lemma `lem:facts` that the five steps use, with `b` as the bound of all "bounded numbers", and `N_*` large compared with `b` and `2^r`.

```lean
structure PL.N2.Ex.Host.Facts {r : ℕ} (H : PL.N2.Ex.Host r) (b : ℕ) : Prop
number of parameters: 3
fields:
  PL.N2.Ex.Host.Facts.fb : H.f ≤ b
  PL.N2.Ex.Host.Facts.row : ∀ (z : Fin H.nB),
      H.N ≤ 4 * ({x : Fin H.nA | ∀ (J : Finset (Fin r)), H.valid x z J}.card + b)
  PL.N2.Ex.Host.Facts.col : ∀ (x : Fin H.nA),
      H.N ≤ 4 * ({z : Fin H.nB | ∀ (J : Finset (Fin r)), H.valid x z J}.card + b)
  PL.N2.Ex.Host.Facts.c1A : ∀ (x : Fin H.nA), x = 0 ∨ x + 1 = 0 → ∀ (z : Fin H.nB), ¬H.emp x z
  PL.N2.Ex.Host.Facts.c1B : ∀ (z : Fin H.nB), z = 0 ∨ z + 1 = 0 → ∀ (x : Fin H.nA), ¬H.emp x z
  PL.N2.Ex.Host.Facts.c2A : ∀ (x : Fin H.nA), x ≠ 0 → x + 1 ≠ 0 → ∃ (z : Fin H.nB), H.emp x z
  PL.N2.Ex.Host.Facts.c2B : ∀ (z : Fin H.nB), z ≠ 0 → z + 1 ≠ 0 → ∃ (x : Fin H.nA), H.emp x z
  PL.N2.Ex.Host.Facts.c3A : ∀ (x : Fin (H.N + 101 + H.f)),
      H.xs x = ↑H.N + 1 → H.N ≤ 2 * ({z : Fin H.nB | H.emp x z}.card + b)
  PL.N2.Ex.Host.Facts.c3B : ∀ (z : Fin H.nB), H.zs z = ↑H.N + 1 → H.N ≤ 2 * ({x : Fin H.nA | H.emp x z}.card + b)
  PL.N2.Ex.Host.Facts.c4A : ∀ (x : Fin (H.N + 101 + H.f)), H.xs x ≤ 100 → {z : Fin H.nB | H.emp x z}.card ≤ b
  PL.N2.Ex.Host.Facts.c4B : ∀ (z : Fin H.nB), H.zs z ≤ 100 → {x : Fin H.nA | H.emp x z}.card ≤ b
  PL.N2.Ex.Host.Facts.d1 : ∀ (k : H.Kn),
      {F : Set H.U | ∃ q ∈ H.Ex, F = H.zer q ∧ H.fn (PL.N2.Ex.Host.U.k k) q = 0}.ncard ≤ b
  PL.N2.Ex.Host.Facts.d2 : {q : PL.N2.Ex.Pt r | q ∈ H.Ex ∧ ∃ (k : H.Ku), (H.capu k) q = 0}.Finite ∧
      {q : PL.N2.Ex.Pt r | q ∈ H.Ex ∧ ∃ (k : H.Ku), (H.capu k) q = 0}.ncard ≤ b
  PL.N2.Ex.Host.Facts.d3 : ∀ p ∈ H.Ex',
      (∃ (x : Fin H.nA) (z : Fin H.nB), p = H.cell x z) ∨
        (∃ (i : Fin H.nA) (z : Fin H.nB), H.EA i z p) ∨ ∃ (x : Fin H.nA) (j : Fin H.nB), H.EB x j p
  PL.N2.Ex.Host.Facts.d3A : ∀ (i : Fin H.nA) (z : Fin H.nB),
      ∀ p ∈ H.Ex', ∀ p' ∈ H.Ex', H.EA i z p → H.EA i z p' → p = p'
  PL.N2.Ex.Host.Facts.d3B : ∀ (x : Fin H.nA) (j : Fin H.nB),
      ∀ p ∈ H.Ex', ∀ p' ∈ H.Ex', H.EB x j p → H.EB x j p' → p = p'
  PL.N2.Ex.Host.Facts.e : ∀ (i : Fin r), ∃ (x : Fin H.nA) (z : Fin H.nB), ∀ (J : Finset (Fin r)), H.valid x z J ↔ i ∈ J
  PL.N2.Ex.Host.Facts.f : ∀ (x : Fin (H.N + 101 + H.f)) (z : Fin H.nB),
      H.xs x = 0 →
        0 < H.zs z →
          H.zs z < ↑H.N →
            ∀ (J : Finset (Fin r)),
              (∀ (k : H.Kn), 0 < (H.capn k) (H.cell x z)) ∧ ∀ (k : H.Ku), 0 < (H.capu k) (H.pt x z J)
  PL.N2.Ex.Host.Facts.big : 2 ^ (r + 8) * (b + 1) ≤ H.N
constructor:
  PL.N2.Ex.Host.Facts.mk {r : ℕ} {H : PL.N2.Ex.Host r} {b : ℕ} (fb : H.f ≤ b)
    (row : ∀ (z : Fin H.nB), H.N ≤ 4 * ({x : Fin H.nA | ∀ (J : Finset (Fin r)), H.valid x z J}.card + b))
    (col : ∀ (x : Fin H.nA), H.N ≤ 4 * ({z : Fin H.nB | ∀ (J : Finset (Fin r)), H.valid x z J}.card + b))
    (c1A : ∀ (x : Fin H.nA), x = 0 ∨ x + 1 = 0 → ∀ (z : Fin H.nB), ¬H.emp x z)
    (c1B : ∀ (z : Fin H.nB), z = 0 ∨ z + 1 = 0 → ∀ (x : Fin H.nA), ¬H.emp x z)
    (c2A : ∀ (x : Fin H.nA), x ≠ 0 → x + 1 ≠ 0 → ∃ (z : Fin H.nB), H.emp x z)
    (c2B : ∀ (z : Fin H.nB), z ≠ 0 → z + 1 ≠ 0 → ∃ (x : Fin H.nA), H.emp x z)
    (c3A : ∀ (x : Fin (H.N + 101 + H.f)), H.xs x = ↑H.N + 1 → H.N ≤ 2 * ({z : Fin H.nB | H.emp x z}.card + b))
    (c3B : ∀ (z : Fin H.nB), H.zs z = ↑H.N + 1 → H.N ≤ 2 * ({x : Fin H.nA | H.emp x z}.card + b))
    (c4A : ∀ (x : Fin (H.N + 101 + H.f)), H.xs x ≤ 100 → {z : Fin H.nB | H.emp x z}.card ≤ b)
    (c4B : ∀ (z : Fin H.nB), H.zs z ≤ 100 → {x : Fin H.nA | H.emp x z}.card ≤ b)
    (d1 : ∀ (k : H.Kn), {F : Set H.U | ∃ q ∈ H.Ex, F = H.zer q ∧ H.fn (PL.N2.Ex.Host.U.k k) q = 0}.ncard ≤ b)
    (d2 :
      {q : PL.N2.Ex.Pt r | q ∈ H.Ex ∧ ∃ (k : H.Ku), (H.capu k) q = 0}.Finite ∧
        {q : PL.N2.Ex.Pt r | q ∈ H.Ex ∧ ∃ (k : H.Ku), (H.capu k) q = 0}.ncard ≤ b)
    (d3 :
      ∀ p ∈ H.Ex',
        (∃ (x : Fin H.nA) (z : Fin H.nB), p = H.cell x z) ∨
          (∃ (i : Fin H.nA) (z : Fin H.nB), H.EA i z p) ∨ ∃ (x : Fin H.nA) (j : Fin H.nB), H.EB x j p)
    (d3A : ∀ (i : Fin H.nA) (z : Fin H.nB), ∀ p ∈ H.Ex', ∀ p' ∈ H.Ex', H.EA i z p → H.EA i z p' → p = p')
    (d3B : ∀ (x : Fin H.nA) (j : Fin H.nB), ∀ p ∈ H.Ex', ∀ p' ∈ H.Ex', H.EB x j p → H.EB x j p' → p = p')
    (e : ∀ (i : Fin r), ∃ (x : Fin H.nA) (z : Fin H.nB), ∀ (J : Finset (Fin r)), H.valid x z J ↔ i ∈ J)
    (f :
      ∀ (x : Fin (H.N + 101 + H.f)) (z : Fin H.nB),
        H.xs x = 0 →
          0 < H.zs z →
            H.zs z < ↑H.N →
              ∀ (J : Finset (Fin r)),
                (∀ (k : H.Kn), 0 < (H.capn k) (H.cell x z)) ∧ ∀ (k : H.Ku), 0 < (H.capu k) (H.pt x z J))
    (big : 2 ^ (r + 8) * (b + 1) ≤ H.N) : H.Facts b
```

Uses: [`PL.N2.Ex.Host.nA`](#def-pl-n2-ex-host-na), [`PL.N2.Ex.Host.U`](#def-pl-n2-ex-host-u), [`PL.N2.Ex.Host`](#def-pl-n2-ex-host), [`PL.N2.Ex.Host.Ex'`](#def-pl-n2-ex-host-ex-prime), [`PL.N2.Ex.Host.cell`](#def-pl-n2-ex-host-cell), [`PL.N2.Ex.Host.Ex`](#def-pl-n2-ex-host-ex), [`PL.N2.Ex.Host.emp`](#def-pl-n2-ex-host-emp), [`PL.N2.Ex.Host.fn`](#def-pl-n2-ex-host-fn), [`PL.N2.Ex.Host.pt`](#def-pl-n2-ex-host-pt), [`PL.N2.Ex.Host.EB`](#def-pl-n2-ex-host-eb), [`PL.N2.Ex.Host.EA`](#def-pl-n2-ex-host-ea), [`PL.N2.Ex.Pl`](#def-pl-n2-ex-pl), [`PL.N2.Ex.Host.valid`](#def-pl-n2-ex-host-valid), [`PL.N2.Ex.Pt`](#def-pl-n2-ex-pt), [`PL.N2.Ex.Host.nB`](#def-pl-n2-ex-host-nb), [`PL.N2.Ex.Host.zs`](#def-pl-n2-ex-host-zs), [`PL.N2.Ex.Host.zer`](#def-pl-n2-ex-host-zer).

### File `Library/NamelessSpaces/StepPoly.lean`

<a id="def-pl-n2-ex-sd"></a>
**`PL.N2.Ex.sd`** (line 40). A list `x` of `n` numbers; the sides of the polygon with the vertices `(x_i, x_i²)` are named by `i`: side `i` joins the vertices `i` and `i + 1`, and the last one joins the last and the first vertex.

```lean
def PL.N2.Ex.sd : {n : ℕ} → [NeZero n] → (Fin n → ℝ) → Fin n → ℝ × ℝ → ℝ :=
fun {n : ℕ} [NeZero n] (x : Fin n → ℝ) (i : Fin n) (p : ℝ × ℝ) ↦
  (if i + 1 = 0 then -1 else 1) * (p.2 - (x i + x (i + 1)) * p.1 + x i * x (i + 1))
```

<a id="def-pl-n2-ex-vt"></a>
**`PL.N2.Ex.vt`** (line 45). The vertex number `k`.

```lean
def PL.N2.Ex.vt : {n : ℕ} → (Fin n → ℝ) → Fin n → ℝ × ℝ :=
fun {n : ℕ} (x : Fin n → ℝ) (k : Fin n) ↦ (x k, x k ^ 2)
```

<a id="def-pl-n2-ex-pg"></a>
**`PL.N2.Ex.Pg`** (line 48). The polygon.

```lean
def PL.N2.Ex.Pg : {n : ℕ} → [NeZero n] → (Fin n → ℝ) → Set (ℝ × ℝ) :=
fun {n : ℕ} [NeZero n] (x : Fin n → ℝ) ↦ {p : ℝ × ℝ | ∀ (i : Fin n), 0 ≤ PL.N2.Ex.sd x i p}
```

Uses: [`PL.N2.Ex.sd`](#def-pl-n2-ex-sd).

### File `Library/NamelessSpaces/StrongShape.lean`

<a id="def-pt4-fdm-w-big-lkp"></a>
**`PT4.Fdm.W.Big.lkP`** (line 56). The linking cap (x - m)² + (z - b₀)² - 4 + 3 s_j as a vector: the coefficients of 1, x, x², z, z² and of s.

```lean
def PT4.Fdm.W.Big.lkP : {r : ℕ} → ℝ → ℝ → Fin r → PT4.Dim.FF r :=
fun {r : ℕ} (m b0 : ℝ) (j : Fin r) ↦ (![m ^ 2 + b0 ^ 2 - 4, -2 * m, 1, -2 * b0, 1], 3 • Pi.single j 1)
```

Uses: [`PT4.Dim.F5`](#def-pt4-dim-f5), [`PT4.Dim.FF`](#def-pt4-dim-ff).

<a id="def-pt4-fdm-w-big-shape"></a>
**`PT4.Fdm.W.Big.Shape`** (line 59). THE DATA OF THE SHAPE of the hosts of a family over S: the numbers k₀, b₀, H', L; the names `Λ` of the columns that are not integers, with the places `pl` and the columns `ξ`; the caps `C` of the arithmetic, functions of (x, X, z, Z); s), among them the linking caps `lk` (two for each i).

```lean
structure PT4.Fdm.W.Big.Shape (r : ℕ) (S KU : Type) : Type 1
number of parameters: 3
fields:
  PT4.Fdm.W.Big.Shape.k0 : ℕ
  PT4.Fdm.W.Big.Shape.b0 : ℕ
  PT4.Fdm.W.Big.Shape.H' : ℕ
  PT4.Fdm.W.Big.Shape.L : ℕ
  PT4.Fdm.W.Big.Shape.Λ : Type
  PT4.Fdm.W.Big.Shape.fΛ : Fintype self.Λ
  PT4.Fdm.W.Big.Shape.ι : Type
  PT4.Fdm.W.Big.Shape.fι : Finite self.ι
  PT4.Fdm.W.Big.Shape.pl : self.Λ → ℕ
  PT4.Fdm.W.Big.Shape.ξ : S → self.Λ → ℝ
  PT4.Fdm.W.Big.Shape.C : S → self.ι → PT4.Arith.Ell
  PT4.Fdm.W.Big.Shape.U : S → KU → PT4.Dim.FF r
  PT4.Fdm.W.Big.Shape.lk : Fin r × Bool → KU
constructor:
  PT4.Fdm.W.Big.Shape.mk {r : ℕ} {S KU : Type} (k0 b0 H' L : ℕ) (Λ : Type) [fΛ : Fintype Λ] (ι : Type) [fι : Finite ι]
    (pl : Λ → ℕ) (ξ : S → Λ → ℝ) (C : S → ι → PT4.Arith.Ell) (U : S → KU → PT4.Dim.FF r) (lk : Fin r × Bool → KU) :
    PT4.Fdm.W.Big.Shape r S KU
```

Uses: [`PT4.Dim.FF`](#def-pt4-dim-ff), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-fdm-w-big-shape-h"></a>
**`PT4.Fdm.W.Big.Shape.H`** (line 81). The half width of the window: H = H' + 20 r + 20.

```lean
def PT4.Fdm.W.Big.Shape.H : {r : ℕ} → {S KU : Type} → PT4.Fdm.W.Big.Shape r S KU → ℕ :=
fun {r : ℕ} {S KU : Type} (D : PT4.Fdm.W.Big.Shape r S KU) ↦ D.H' + 20 * r + 20
```

Uses: [`PT4.Fdm.W.Big.Shape`](#def-pt4-fdm-w-big-shape).

<a id="def-pt4-fdm-w-big-shape-n"></a>
**`PT4.Fdm.W.Big.Shape.n`** (line 84). The number of the columns: the integers 0, …, N₁ + 100 and the names Λ.

```lean
def PT4.Fdm.W.Big.Shape.n : {r : ℕ} → {S KU : Type} → PT4.Fdm.W.Big.Shape r S KU → ℕ → ℕ :=
fun {r : ℕ} {S KU : Type} (D : PT4.Fdm.W.Big.Shape r S KU) (N1 : ℕ) ↦ N1 + Fintype.card D.Λ + 100 + 1
```

Uses: [`PT4.Fdm.W.Big.Shape`](#def-pt4-fdm-w-big-shape).

<a id="def-pt4-fdm-w-big-shape-cl"></a>
**`PT4.Fdm.W.Big.Shape.cl`** (line 87). The columns in increasing order.

```lean
def PT4.Fdm.W.Big.Shape.cl : {r : ℕ} → {S KU : Type} → PT4.Fdm.W.Big.Shape r S KU → ℕ → S → ℕ → ℝ :=
fun {r : ℕ} {S KU : Type} (D : PT4.Fdm.W.Big.Shape r S KU) (N1 : ℕ) (y : S) (t : ℕ) ↦
  PT4.Arith.col N1 (PT4.Per.XF (D.ξ y)) t
```

Uses: [`PT4.Fdm.W.Big.Shape`](#def-pt4-fdm-w-big-shape), [`PT4.Arith.col`](#def-pt4-arith-col), [`PT4.Per.XF`](#def-pt4-per-xf).

<a id="def-pt4-fdm-w-big-shape-cp"></a>
**`PT4.Fdm.W.Big.Shape.Cp`** (line 90). The names of the caps that are functions of (x, X, z, Z): the caps of the arithmetic and the frame caps (Table A.3) for N₁, M₁.

```lean
@[reducible] def PT4.Fdm.W.Big.Shape.Cp : {r : ℕ} → {S KU : Type} → PT4.Fdm.W.Big.Shape r S KU → ℕ → ℕ → Type :=
fun {r : ℕ} {S KU : Type} (D : PT4.Fdm.W.Big.Shape r S KU) (N1 M1 : ℕ) ↦
  D.ι ⊕ { d : PT4.Arith.Ix0 // PT4.Arith.Ix0.Ok N1 M1 (Fintype.card D.Λ) d }
```

Uses: [`PT4.Fdm.W.Big.Shape`](#def-pt4-fdm-w-big-shape), [`PT4.Arith.Ix0.Ok`](#def-pt4-arith-ix0-ok), [`PT4.Arith.Ix0`](#def-pt4-arith-ix0).

<a id="def-pt4-fdm-w-big-shape-cap"></a>
**`PT4.Fdm.W.Big.Shape.cap`** (line 93). These caps.

```lean
def PT4.Fdm.W.Big.Shape.cap : {r : ℕ} →
  {S KU : Type} → (D : PT4.Fdm.W.Big.Shape r S KU) → (N1 M1 : ℕ) → S → D.Cp N1 M1 → PT4.Arith.Ell :=
fun {r : ℕ} {S KU : Type} (D : PT4.Fdm.W.Big.Shape r S KU) (N1 M1 : ℕ) (y : S) ↦
  PT4.Cls.EE N1 M1 (Fintype.card D.Λ) (PT4.Per.XF (D.ξ y)) (D.C y)
```

Uses: [`PT4.Fdm.W.Big.Shape`](#def-pt4-fdm-w-big-shape), [`PT4.Cls.EE`](#def-pt4-cls-ee), [`PT4.Per.XF`](#def-pt4-per-xf), [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.Fdm.W.Big.Shape.Cp`](#def-pt4-fdm-w-big-shape-cp).

<a id="def-pt4-fdm-w-big-shape-lst"></a>
**`PT4.Fdm.W.Big.Shape.lst`** (line 96). THE LIST of the vertex vectors of the host for N₁, M₁:

```lean
def PT4.Fdm.W.Big.Shape.lst : {r : ℕ} →
  {S KU : Type} →
    (D : PT4.Fdm.W.Big.Shape r S KU) →
      (N1 M1 : ℕ) → S → PT4.Dim.Ix (D.n N1) (PT4.Arith.mm M1) (D.Cp N1 M1) r KU → PT4.Dim.FF r :=
fun {r : ℕ} {S KU : Type} (D : PT4.Fdm.W.Big.Shape r S KU) (N1 M1 : ℕ) (y : S) ↦
  (PT4.Dm.gbase (D.n N1) (PT4.Arith.mm M1) (D.cl N1 y) (fun (c : ℕ) ↦ ↑c) (D.cap N1 M1 y)
        fun (x : ZMod (D.n N1)) (x_1 : ZMod (PT4.Arith.mm M1)) ↦ True).vec
    (D.U y)
```

Uses: [`PT4.Arith.mm`](#def-pt4-arith-mm), [`PT4.Dm.gbase`](#def-pt4-dm-gbase), [`PT4.Fdm.W.Big.Shape`](#def-pt4-fdm-w-big-shape), [`PT4.Fdm.W.Big.Shape.n`](#def-pt4-fdm-w-big-shape-n), [`PT4.Dim.FF`](#def-pt4-dim-ff), [`PT4.Dim.Ix`](#def-pt4-dim-ix), [`PT4.Fdm.W.Big.Shape.cl`](#def-pt4-fdm-w-big-shape-cl), [`PT4.Fdm.W.Big.Shape.cap`](#def-pt4-fdm-w-big-shape-cap), [`PT4.Dim.Base.vec`](#def-pt4-dim-base-vec), [`PT4.Fdm.W.Big.Shape.Cp`](#def-pt4-fdm-w-big-shape-cp).

<a id="def-pt4-fdm-w-big-shape-ok"></a>
**`PT4.Fdm.W.Big.Shape.Ok`** (line 100). THE PROPERTIES OF THE SHAPE that the paper recalls from [MF, Appendix A].

```lean
structure PT4.Fdm.W.Big.Shape.Ok {r : ℕ} {S KU : Type} (D : PT4.Fdm.W.Big.Shape r S KU) : Prop
number of parameters: 4
fields:
  PT4.Fdm.W.Big.Shape.Ok.ne : Nonempty D.Λ
  PT4.Fdm.W.Big.Shape.Ok.hk : D.H + 10 < D.k0
  PT4.Fdm.W.Big.Shape.Ok.hb : D.H < D.b0
  PT4.Fdm.W.Big.Shape.Ok.hL : D.k0 + D.H + 10 ≤ D.L ∧ D.b0 + D.H + 2 ≤ D.L ∧ ∀ (a : D.Λ), D.pl a + 10 ≤ D.L
  PT4.Fdm.W.Big.Shape.Ok.core : ∀ (N1 M1 : ℕ), D.L ≤ N1 → D.L ≤ M1 → PT4.Per.Core N1 M1 D.pl D.ξ D.C
  PT4.Fdm.W.Big.Shape.Ok.win : ∀ (y : S) (i : D.ι) (x z : ℝ), ↑D.b0 - ↑D.H ≤ z → 0 < (D.C y i).F x z
  PT4.Fdm.W.Big.Shape.Ok.edge : ∀ (y : S) (i : D.ι) (x z : ℝ), x < 10 ∨ z ≤ 1 → 0 < (D.C y i).F x z
  PT4.Fdm.W.Big.Shape.Ok.link : ∀ (y : S) (p : Fin r × Bool),
      D.U y (D.lk p) = PT4.Fdm.W.Big.lkP (↑(D.k0 + D.H' + 10 * PT4.Fdm.W.Big.jn p)) (↑D.b0) p.1
  PT4.Fdm.W.Big.Shape.Ok.lki : Function.Injective D.lk
  PT4.Fdm.W.Big.Shape.Ok.up : ∀ (y : S) (u : KU),
      (∀ (p : Fin r × Bool), u ≠ D.lk p) →
        ∀ (p q : ℝ × ℝ) (τ : Fin r → ℝ),
          p.1 ^ 2 ≤ p.2 →
            q.1 ^ 2 ≤ q.2 →
              (∀ (l : Fin r), 0 ≤ τ l ∧ τ l ≤ 1) →
                (PT4.Dm.pnt p q τ) (D.U y u) ≤ 0 →
                  p.2 - 2 * ↑D.k0 * p.1 + ↑D.k0 ^ 2 < ↑D.H' ^ 2 ∧ q.2 - 2 * ↑D.b0 * q.1 + ↑D.b0 ^ 2 < ↑D.H' ^ 2
constructor:
  PT4.Fdm.W.Big.Shape.Ok.mk {r : ℕ} {S KU : Type} {D : PT4.Fdm.W.Big.Shape r S KU} (ne : Nonempty D.Λ)
    (hk : D.H + 10 < D.k0) (hb : D.H < D.b0)
    (hL : D.k0 + D.H + 10 ≤ D.L ∧ D.b0 + D.H + 2 ≤ D.L ∧ ∀ (a : D.Λ), D.pl a + 10 ≤ D.L)
    (core : ∀ (N1 M1 : ℕ), D.L ≤ N1 → D.L ≤ M1 → PT4.Per.Core N1 M1 D.pl D.ξ D.C)
    (win : ∀ (y : S) (i : D.ι) (x z : ℝ), ↑D.b0 - ↑D.H ≤ z → 0 < (D.C y i).F x z)
    (edge : ∀ (y : S) (i : D.ι) (x z : ℝ), x < 10 ∨ z ≤ 1 → 0 < (D.C y i).F x z)
    (link :
      ∀ (y : S) (p : Fin r × Bool),
        D.U y (D.lk p) = PT4.Fdm.W.Big.lkP (↑(D.k0 + D.H' + 10 * PT4.Fdm.W.Big.jn p)) (↑D.b0) p.1)
    (lki : Function.Injective D.lk)
    (up :
      ∀ (y : S) (u : KU),
        (∀ (p : Fin r × Bool), u ≠ D.lk p) →
          ∀ (p q : ℝ × ℝ) (τ : Fin r → ℝ),
            p.1 ^ 2 ≤ p.2 →
              q.1 ^ 2 ≤ q.2 →
                (∀ (l : Fin r), 0 ≤ τ l ∧ τ l ≤ 1) →
                  (PT4.Dm.pnt p q τ) (D.U y u) ≤ 0 →
                    p.2 - 2 * ↑D.k0 * p.1 + ↑D.k0 ^ 2 < ↑D.H' ^ 2 ∧ q.2 - 2 * ↑D.b0 * q.1 + ↑D.b0 ^ 2 < ↑D.H' ^ 2) :
    D.Ok
```

Uses: [`PT4.Fdm.W.Big.Shape`](#def-pt4-fdm-w-big-shape), [`PT4.Dim.F5`](#def-pt4-dim-f5), [`PT4.Per.Core`](#def-pt4-per-core), [`PT4.Fdm.W.Big.lkP`](#def-pt4-fdm-w-big-lkp), [`PT4.Dm.pnt`](#def-pt4-dm-pnt), [`PT4.Dim.FF`](#def-pt4-dim-ff), [`PT4.Fdm.W.Big.Shape.H`](#def-pt4-fdm-w-big-shape-h), [`PT4.Fdm.W.Big.jn`](#def-pt4-fdm-w-big-jn), [`PT4.Arith.Ell.F`](#def-pt4-arith-ell-f).

### File `Library/NamelessSpaces/StrongWindow.lean`

<a id="def-pt4-fdm-w-big-jn"></a>
**`PT4.Fdm.W.Big.jn`** (line 44). The number j, 1 ≤ j ≤ 2 r, of a linking cap.

```lean
def PT4.Fdm.W.Big.jn : {r : ℕ} → Fin r × Bool → ℕ :=
fun {r : ℕ} (p : Fin r × Bool) ↦ 2 * ↑p.1 + if p.2 = true then 2 else 1
```

### File `Library/NamelessSpacesExact/BoundedModel.lean`

<a id="def-pt4-cor-rn"></a>
**`PT4.Cor.rn`** (line 139). The realization `σ w`: the realization `w` with the names changed by `σ`, so `(σ w)_(σ a) = w_a`.

```lean
def PT4.Cor.rn : {V : Type} → {d : ℕ} → {v : V → Fin d → ℝ} → ↥(PT4.Grp.combAut v) → PT4.G.Real v → PT4.G.Real v :=
fun {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (σ : ↥(PT4.Grp.combAut v)) (w : PT4.G.Real v) ↦
  (PT4.Cor.rn._proof_1 σ w).choose
```

Uses: [`PT4.Grp.combAut`](#def-pt4-grp-combaut), [`PU6.IsCombIso`](#def-pu6-iscombiso), [`PT4.G.Real`](#def-pt4-g-real), [`PU6.IsPolytope`](#def-pu6-ispolytope).

### File `Library/NamelessSpacesExact/Main.lean`

<a id="def-pt4-cor-sareal"></a>
**`PT4.Cor.SaReal`** (line 44). Semialgebraic in the usual sense: a finite union of sets given by finitely many real polynomial equations and strict inequalities.

```lean
def PT4.Cor.SaReal : {ν : Type} → Set (ν → ℝ) → Prop :=
fun {ν : Type} (B : Set (ν → ℝ)) ↦
  ∃ (F : Set (Set (ν → ℝ))),
    F.Finite ∧
      (∀ A ∈ F,
          ∃ (E : Finset (MvPolynomial ν ℝ)) (P : Finset (MvPolynomial ν ℝ)),
            A = {x : ν → ℝ | (∀ f ∈ E, (MvPolynomial.eval x) f = 0) ∧ ∀ f ∈ P, 0 < (MvPolynomial.eval x) f}) ∧
        B = ⋃₀ F
```

<a id="def-pt4-cor-opens"></a>
**`PT4.Cor.OpenS`** (line 48). The open simplex on the finite set s of points.

```lean
def PT4.Cor.OpenS : {ν : Type} → Finset (ν → ℝ) → Set (ν → ℝ) :=
fun {ν : Type} (s : Finset (ν → ℝ)) ↦
  {x : ν → ℝ | ∃ (c : (ν → ℝ) → ℝ), (∀ p ∈ s, 0 < c p) ∧ ∑ p ∈ s, c p = 1 ∧ ∑ p ∈ s, c p • p = x}
```

<a id="def-pt4-cor-lojasiewicz"></a>
**`PT4.Cor.Lojasiewicz`** (line 51). THE CITED THEOREM (S.

```lean
def PT4.Cor.Lojasiewicz : Prop :=
∀ (ν : Type) [Finite ν] (B : Set (ν → ℝ)),
  Bornology.IsBounded B →
    PT4.Cor.SaReal B →
      ∃ (K : Geometry.SimplicialComplex ℝ (ν → ℝ)) (τ : ↑K.space ≃ₜ ↑(closure B)),
        K.faces.Finite ∧
          ∀ s ∈ K.faces,
            (∀ (x : ↑K.space), ↑x ∈ PT4.Cor.OpenS s → ↑(τ x) ∈ B) ∨ ∀ (x : ↑K.space), ↑x ∈ PT4.Cor.OpenS s → ↑(τ x) ∉ B
```

Uses: [`PT4.Cor.OpenS`](#def-pt4-cor-opens), [`PT4.Cor.SaReal`](#def-pt4-cor-sareal).

### File `Library/NumberFields/Defs.lean`

<a id="def-pt4-arith-ix0-ctoridx"></a>
**`PT4.Arith.Ix0.ctorIdx`** (line None). The number of the kind of a cap name (0 to 8). Lean makes this function by itself.

```lean
protected def PT4.Arith.Ix0.ctorIdx : PT4.Arith.Ix0 → ℕ :=
fun (x : PT4.Arith.Ix0) ↦
  PT4.Arith.Ix0.casesOn x (fun (z : ℕ) (s : Fin 3) ↦ 0) (fun (j : ℕ) ↦ 1) (fun (j : ℕ) ↦ 2)
    (fun (t : ℕ) (s : Fin 3) ↦ 3) (fun (i : ℕ) ↦ 4) (fun (i : ℕ) ↦ 5) 6 7 8
```

Uses: [`PT4.Arith.Ix0`](#def-pt4-arith-ix0).

<a id="def-pt4-arith-pt"></a>
**`PT4.Arith.pt`** (line 47). The point of the parabola with the parameter t.

```lean
def PT4.Arith.pt : ℝ → ℝ × ℝ :=
fun (t : ℝ) ↦ (t, t ^ 2)
```

<a id="def-pt4-arith-ell"></a>
**`PT4.Arith.Ell`** (line 50). An ellipse F(x,z) = la (x-c)^2 + mu (z-d)^2 - rho.

```lean
structure PT4.Arith.Ell : Type
number of parameters: 0
fields:
  PT4.Arith.Ell.la : ℝ
  PT4.Arith.Ell.mu : ℝ
  PT4.Arith.Ell.rho : ℝ
  PT4.Arith.Ell.c : ℝ
  PT4.Arith.Ell.d : ℝ
constructor:
  PT4.Arith.Ell.mk (la mu rho c d : ℝ) : PT4.Arith.Ell
```

<a id="def-pt4-arith-ell-f"></a>
**`PT4.Arith.Ell.F`** (line 54). Its equation.

```lean
def PT4.Arith.Ell.F : PT4.Arith.Ell → ℝ → ℝ → ℝ :=
fun (w : PT4.Arith.Ell) (x z : ℝ) ↦ w.la * (x - w.c) ^ 2 + w.mu * (z - w.d) ^ 2 - w.rho
```

Uses: [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-arith-ell-vec"></a>
**`PT4.Arith.Ell.vec`** (line 57). Its vector of coefficients of (1, x, x^2, z, z^2).

```lean
def PT4.Arith.Ell.vec : PT4.Arith.Ell → Fin 5 → ℝ :=
fun (w : PT4.Arith.Ell) ↦ ![w.la * w.c ^ 2 + w.mu * w.d ^ 2 - w.rho, -2 * w.la * w.c, w.la, -2 * w.mu * w.d, w.mu]
```

Uses: [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-arith-aff"></a>
**`PT4.Arith.aff`** (line 60). An affine function on the plane.

```lean
def PT4.Arith.aff : (Fin 3 → ℝ) → ℝ × ℝ → ℝ :=
fun (f : Fin 3 → ℝ) (p : ℝ × ℝ) ↦ f 0 + f 1 * p.1 + f 2 * p.2
```

<a id="def-pt4-arith-cols"></a>
**`PT4.Arith.Cols`** (line 63). The integers 0, .., N and the extra numbers X.

```lean
def PT4.Arith.Cols : ℕ → Finset ℝ → Set ℝ :=
fun (N : ℕ) (X : Finset ℝ) ↦ {x : ℝ | x ∈ X ∨ ∃ k ≤ N, x = ↑k}
```

<a id="def-pt4-arith-mm"></a>
**`PT4.Arith.mm`** (line 84). Number of rows.

```lean
@[reducible] def PT4.Arith.mm : ℕ → ℕ :=
fun (M1 : ℕ) ↦ M1 + 100 + 1
```

<a id="def-pt4-arith-colset"></a>
**`PT4.Arith.colSet`** (line 87). The columns 0, .., N1+100 and X.

```lean
def PT4.Arith.colSet : ℕ → Finset ℝ → Finset ℝ :=
fun (N1 : ℕ) (X : Finset ℝ) ↦ X ∪ Finset.image (fun (k : ℕ) ↦ ↑k) (Finset.range (N1 + 101))
```

<a id="def-pt4-arith-col"></a>
**`PT4.Arith.col`** (line 90). Column number t, in the order of the real numbers.

```lean
def PT4.Arith.col : ℕ → Finset ℝ → ℕ → ℝ :=
fun (N1 : ℕ) (X : Finset ℝ) (t : ℕ) ↦ ((PT4.Arith.colSet N1 X).sort fun (x1 x2 : ℝ) ↦ x1 ≤ x2).getD t 0
```

Uses: [`PT4.Arith.colSet`](#def-pt4-arith-colset).

<a id="def-pt4-arith-ix0"></a>
**`PT4.Arith.Ix0`** (line 94). Names of the caps C0: rdom z s = domino cap number s in row z; rD j, rX j = the caps D'(.,j), X'(.,j); cdom t s = domino cap number s in column t; cD i, cX i = the caps D(i,.), X(i,.); three level caps.

```lean
inductive PT4.Arith.Ix0 : Type
number of parameters: 0
constructors:
PT4.Arith.Ix0.rdom : ℕ → Fin 3 → PT4.Arith.Ix0
PT4.Arith.Ix0.rD : ℕ → PT4.Arith.Ix0
PT4.Arith.Ix0.rX : ℕ → PT4.Arith.Ix0
PT4.Arith.Ix0.cdom : ℕ → Fin 3 → PT4.Arith.Ix0
PT4.Arith.Ix0.cD : ℕ → PT4.Arith.Ix0
PT4.Arith.Ix0.cX : ℕ → PT4.Arith.Ix0
PT4.Arith.Ix0.L1 : PT4.Arith.Ix0
PT4.Arith.Ix0.L2 : PT4.Arith.Ix0
PT4.Arith.Ix0.L3 : PT4.Arith.Ix0
```

<a id="def-pt4-arith-ix0-ok"></a>
**`PT4.Arith.Ix0.Ok`** (line 106). The ranges of the numbers (k = number of further columns).

```lean
def PT4.Arith.Ix0.Ok : ℕ → ℕ → ℕ → PT4.Arith.Ix0 → Prop :=
fun (N1 M1 k : ℕ) (x : PT4.Arith.Ix0) ↦
  match x with
  | PT4.Arith.Ix0.rdom z s => 1 ≤ z ∧ z ≤ M1 + 99
  | PT4.Arith.Ix0.rD j => 1 ≤ j ∧ j ≤ M1 + 98
  | PT4.Arith.Ix0.rX j => 2 ≤ j ∧ j ≤ M1 + 98
  | PT4.Arith.Ix0.cdom t s => 1 ≤ t ∧ t ≤ N1 + k + 99
  | PT4.Arith.Ix0.cD i => 1 ≤ i ∧ i ≤ N1 + 98
  | PT4.Arith.Ix0.cX i => 2 ≤ i ∧ i ≤ N1 + 98
  | x => True
```

Uses: [`PT4.Arith.Ix0`](#def-pt4-arith-ix0).

<a id="def-pt4-arith-pr"></a>
**`PT4.Arith.PR`** (line 116). First column of the block that serves row z.

```lean
def PT4.Arith.PR : ℕ → ℕ → ℕ → ℕ :=
fun (N1 M1 z : ℕ) ↦ if M1 + 57 ≤ z ∧ z ≤ M1 + 97 then N1 + 60 else N1
```

<a id="def-pt4-arith-pc"></a>
**`PT4.Arith.PC`** (line 119). First row of the block that serves a column with the number (or value) t; e = N1 + k for numbers, e = N1 for values.

```lean
def PT4.Arith.PC : ℕ → ℕ → ℕ → ℕ :=
fun (e M1 t : ℕ) ↦ if e ≤ t + 3 ∧ t ≤ e + 37 then M1 + 60 else M1
```

<a id="def-pt4-arith-ed"></a>
**`PT4.Arith.eD`** (line 122). D(i,j): (x-i)(x-i-1)/2 + (z-j)^2 - 1.

```lean
def PT4.Arith.eD : ℝ → ℝ → PT4.Arith.Ell :=
fun (i j : ℝ) ↦ { la := 1 / 2, mu := 1, rho := 9 / 8, c := i + 1 / 2, d := j }
```

Uses: [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-arith-ed-prime"></a>
**`PT4.Arith.eD'`** (line 125). D'(i,j): (x-i)^2 - 1 + (z-j)(z-j-1)/2.

```lean
def PT4.Arith.eD' : ℝ → ℝ → PT4.Arith.Ell :=
fun (i j : ℝ) ↦ { la := 1, mu := 1 / 2, rho := 9 / 8, c := i, d := j + 1 / 2 }
```

Uses: [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-arith-ex"></a>
**`PT4.Arith.eX`** (line 128). X(i,j): ((x-i)^2 - 1)/3 + (z-j)^2 - 1.

```lean
def PT4.Arith.eX : ℝ → ℝ → PT4.Arith.Ell :=
fun (i j : ℝ) ↦ { la := 1 / 3, mu := 1, rho := 4 / 3, c := i, d := j }
```

Uses: [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-arith-ex-prime"></a>
**`PT4.Arith.eX'`** (line 131). X'(i,j): (x-i)^2 - 1 + ((z-j)^2 - 1)/3.

```lean
def PT4.Arith.eX' : ℝ → ℝ → PT4.Arith.Ell :=
fun (i j : ℝ) ↦ { la := 1, mu := 1 / 3, rho := 4 / 3, c := i, d := j }
```

Uses: [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-arith-ec"></a>
**`PT4.Arith.eC`** (line 134). Domino cap in the column y with the neighbours x < y < x': (t-x)(t-x')/((y-x)(x'-y)) + (z-j)(z-j-1)/2.

```lean
def PT4.Arith.eC : ℝ → ℝ → ℝ → ℝ → PT4.Arith.Ell :=
fun (x y x' j : ℝ) ↦
  { la := 1 / ((y - x) * (x' - y)), mu := 1 / 2, rho := (x' - x) ^ 2 / (4 * ((y - x) * (x' - y))) + 1 / 8,
    c := (x + x') / 2, d := j + 1 / 2 }
```

Uses: [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-arith-cap0"></a>
**`PT4.Arith.cap0`** (line 138). The caps C0.

```lean
def PT4.Arith.cap0 : ℕ → ℕ → Finset ℝ → PT4.Arith.Ix0 → PT4.Arith.Ell :=
fun (N1 M1 : ℕ) (X : Finset ℝ) (x : PT4.Arith.Ix0) ↦
  match x with
  | PT4.Arith.Ix0.rdom z s => PT4.Arith.eD ↑(PT4.Arith.PR N1 M1 z + 1 + 4 * ↑s + 2 * (z % 2)) ↑z
  | PT4.Arith.Ix0.rD j => PT4.Arith.eD' ↑(PT4.Arith.PR N1 M1 j + 15 + 3 * (j % 3)) ↑j
  | PT4.Arith.Ix0.rX j => PT4.Arith.eX' ↑(PT4.Arith.PR N1 M1 j + 24 + 3 * (j % 4)) ↑j
  | PT4.Arith.Ix0.cdom t s =>
    PT4.Arith.eC (PT4.Arith.col N1 X (t - 1)) (PT4.Arith.col N1 X t) (PT4.Arith.col N1 X (t + 1))
      ↑(PT4.Arith.PC (N1 + X.card) M1 t + 1 + 4 * ↑s + 2 * (t % 2))
  | PT4.Arith.Ix0.cD i => PT4.Arith.eD ↑i ↑(PT4.Arith.PC N1 M1 i + 15 + 3 * (i % 3))
  | PT4.Arith.Ix0.cX i => PT4.Arith.eX ↑i ↑(PT4.Arith.PC N1 M1 i + 24 + 3 * (i % 4))
  | PT4.Arith.Ix0.L1 => { la := 15, mu := 1, rho := 64, c := ↑N1 + 40, d := ↑M1 + 45 }
  | PT4.Arith.Ix0.L2 => { la := 15, mu := 4, rho := 256, c := ↑N1 + 48, d := ↑M1 + 45 }
  | PT4.Arith.Ix0.L3 => { la := 1, mu := 15, rho := 64, c := ↑N1 + 47, d := ↑M1 + 56 }
```

Uses: [`PT4.Arith.PR`](#def-pt4-arith-pr), [`PT4.Arith.eD`](#def-pt4-arith-ed), [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.Arith.col`](#def-pt4-arith-col), [`PT4.Arith.PC`](#def-pt4-arith-pc), [`PT4.Arith.eC`](#def-pt4-arith-ec), [`PT4.Arith.eX`](#def-pt4-arith-ex), [`PT4.Arith.Ix0`](#def-pt4-arith-ix0), [`PT4.Arith.eX'`](#def-pt4-arith-ex-prime), [`PT4.Arith.eD'`](#def-pt4-arith-ed-prime).

<a id="def-pt4-arith-side"></a>
**`PT4.Arith.side`** (line 177). The side between the numbers f t and f (t+1) (cyclic, n numbers): coefficients of 1, x, x^2.

```lean
def PT4.Arith.side : ℕ → (ℕ → ℝ) → ℕ → Fin 3 → ℝ :=
fun (n : ℕ) (f : ℕ → ℝ) (t : ℕ) ↦
  if t + 1 < n then ![f t * f (t + 1), -(f t + f (t + 1)), 1] else ![-(f t * f 0), f t + f 0, -1]
```

### File `Library/NumberFields/Exist.lean`

<a id="def-pt4-arith-tl"></a>
**`PT4.Arith.TL`** (line 116). The form of a cell as a linear map.

```lean
def PT4.Arith.TL : ℝ × ℝ → ℝ × ℝ → Module.Dual ℝ (Fin 5 → ℝ) :=
fun (p q : ℝ × ℝ) ↦
  { toFun := fun (e : Fin 5 → ℝ) ↦ PT4.Red.T p q e, map_add' := PT4.Arith.TL._proof_1 p q,
    map_smul' := PT4.Arith.TL._proof_2 p q }
```

Uses: [`PT4.Red.T`](#def-pt4-red-t).

### File `Library/NumberFields/Reduct.lean`

<a id="def-pt4-red-t"></a>
**`PT4.Red.T`** (line 567). The form of a cell in coordinates: x = [f,g], f = x0 + x1 p1 + x2 p2, g = x3 q1 + x4 q2.

```lean
def PT4.Red.T : ℝ × ℝ → ℝ × ℝ → (Fin 5 → ℝ) → ℝ :=
fun (p q : ℝ × ℝ) (x : Fin 5 → ℝ) ↦ x 0 + p.1 * x 1 + p.2 * x 2 + q.1 * x 3 + q.2 * x 4
```

### File `Library/PerClass/Core.lean`

<a id="def-pt4-per-cv"></a>
**`PT4.Per.cv`** (line 49). The column with the name τ: an integer or a further column.

```lean
def PT4.Per.cv : {Λ : Type} → (Λ → ℝ) → ℕ ⊕ Λ → ℝ :=
fun {Λ : Type} (ξ : Λ → ℝ) ↦ Sum.elim (fun (m : ℕ) ↦ ↑m) ξ
```

<a id="def-pt4-per-in"></a>
**`PT4.Per.In`** (line 52). The names of the columns of the host.

```lean
def PT4.Per.In : {Λ : Type} → ℕ → ℕ ⊕ Λ → Prop :=
fun {Λ : Type} (N1 : ℕ) ↦ Sum.elim (fun (m : ℕ) ↦ m ≤ N1 + 100) fun (x : Λ) ↦ True
```

<a id="def-pt4-per-xf"></a>
**`PT4.Per.XF`** (line 55). The set of the values of the further columns.

```lean
def PT4.Per.XF : {Λ : Type} → [Fintype Λ] → (Λ → ℝ) → Finset ℝ :=
fun {Λ : Type} [Fintype Λ] (ξ : Λ → ℝ) ↦ Finset.image ξ Finset.univ
```

<a id="def-pt4-per-nxt"></a>
**`PT4.Per.Nxt`** (line 71). Neighbouring columns.

```lean
def PT4.Per.Nxt : {Λ : Type} → ℕ → (Λ → ℝ) → ℕ ⊕ Λ → ℕ ⊕ Λ → Prop :=
fun {Λ : Type} (N1 : ℕ) (ξ : Λ → ℝ) (s t : ℕ ⊕ Λ) ↦
  PT4.Per.In N1 s ∧
    PT4.Per.In N1 t ∧
      PT4.Per.cv ξ s < PT4.Per.cv ξ t ∧
        ∀ (r : ℕ ⊕ Λ), PT4.Per.In N1 r → ¬(PT4.Per.cv ξ s < PT4.Per.cv ξ r ∧ PT4.Per.cv ξ r < PT4.Per.cv ξ t)
```

Uses: [`PT4.Per.In`](#def-pt4-per-in), [`PT4.Per.cv`](#def-pt4-per-cv).

<a id="def-pt4-per-cvx"></a>
**`PT4.Per.Cvx`** (line 74). The points B are in convex position in the order of the columns: the line of two neighbours has all other points on one side.

```lean
def PT4.Per.Cvx : {Λ : Type} → ℕ → (Λ → ℝ) → (ℕ ⊕ Λ → ℝ × ℝ) → Prop :=
fun {Λ : Type} (N1 : ℕ) (ξ : Λ → ℝ) (B : ℕ ⊕ Λ → ℝ × ℝ) ↦
  ∀ (s t : ℕ ⊕ Λ),
    PT4.Per.Nxt N1 ξ s t →
      ∃ (u : ℝ) (v : ℝ) (w : ℝ),
        u + v * (B s).1 + w * (B s).2 = 0 ∧
          u + v * (B t).1 + w * (B t).2 = 0 ∧
            ∀ (r : ℕ ⊕ Λ), PT4.Per.In N1 r → r ≠ s → r ≠ t → 0 < u + v * (B r).1 + w * (B r).2
```

Uses: [`PT4.Per.Nxt`](#def-pt4-per-nxt), [`PT4.Per.In`](#def-pt4-per-in).

<a id="def-pt4-per-capok"></a>
**`PT4.Per.CapOK`** (line 78). The points B satisfy the conditions of the cap w: a form f + g is zero at the rim cells and is not constant 0 in a row.

```lean
def PT4.Per.CapOK : {Λ : Type} → ℕ → PT4.Arith.Ell → (Λ → ℝ) → (ℕ ⊕ Λ → ℝ × ℝ) → Prop :=
fun {Λ : Type} (M1 : ℕ) (w : PT4.Arith.Ell) (ξ : Λ → ℝ) (B : ℕ ⊕ Λ → ℝ × ℝ) ↦
  ∃ (f : Fin 3 → ℝ) (g : Fin 3 → ℝ),
    (∀ (τ : ℕ ⊕ Λ) (z : ℕ),
        w.F (PT4.Per.cv ξ τ) ↑z = 0 → PT4.Arith.aff f (B τ) + PT4.Arith.aff g (PT4.Arith.pt ↑z) = 0) ∧
      ∀ z ≤ M1, ∃ (p0 : ℝ × ℝ), PT4.Arith.aff f p0 + PT4.Arith.aff g (PT4.Arith.pt ↑z) ≠ 0
```

Uses: [`PT4.Arith.pt`](#def-pt4-arith-pt), [`PT4.Arith.aff`](#def-pt4-arith-aff), [`PT4.Arith.Ell.F`](#def-pt4-arith-ell-f), [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.Per.cv`](#def-pt4-per-cv).

<a id="def-pt4-per-names"></a>
**`PT4.Per.Names`** (line 82). Names of further columns with places; the order does not depend on y.

```lean
structure PT4.Per.Names {Λ Y : Type} (N1 : ℕ) (pl : Λ → ℕ) (ξ : Y → Λ → ℝ) : Prop
number of parameters: 5
fields:
  PT4.Per.Names.pl4 : ∀ (a : Λ), 4 ≤ pl a ∧ pl a < N1
  PT4.Per.Names.od : ∀ (a : Λ), pl a % 12 = 3 ∨ pl a % 12 = 7
  PT4.Per.Names.bd : ∀ (y : Y) (a : Λ), ↑(pl a) < ξ y a ∧ ξ y a < ↑(pl a) + 1
  PT4.Per.Names.ord : ∀ (y y' : Y) (a b : Λ), ξ y a < ξ y b → ξ y' a < ξ y' b
  PT4.Per.Names.inx : ∀ (y : Y) (a b : Λ), ξ y a = ξ y b → a = b
constructor:
  PT4.Per.Names.mk {Λ Y : Type} {N1 : ℕ} {pl : Λ → ℕ} {ξ : Y → Λ → ℝ} (pl4 : ∀ (a : Λ), 4 ≤ pl a ∧ pl a < N1)
    (od : ∀ (a : Λ), pl a % 12 = 3 ∨ pl a % 12 = 7) (bd : ∀ (y : Y) (a : Λ), ↑(pl a) < ξ y a ∧ ξ y a < ↑(pl a) + 1)
    (ord : ∀ (y y' : Y) (a b : Λ), ξ y a < ξ y b → ξ y' a < ξ y' b) (inx : ∀ (y : Y) (a b : Λ), ξ y a = ξ y b → a = b) :
    PT4.Per.Names N1 pl ξ
```

<a id="def-pt4-per-core"></a>
**`PT4.Per.Core`** (line 90). The data of a family of hosts: the caps have the same cells below and at zero for all `y`; caps with neighbouring cells below zero are equal; and points in convex position that satisfy the conditions of the caps belong to one of the `y`.

```lean
structure PT4.Per.Core {Λ Y ι : Type} [Fintype Λ] (N1 M1 : ℕ) (pl : Λ → ℕ) (ξ : Y → Λ → ℝ) (C : Y → ι → PT4.Arith.Ell) :
  Prop
number of parameters: 9
fields:
  PT4.Per.Core.nm : PT4.Per.Names N1 pl ξ
  PT4.Per.Core.sys : ∀ (y : Y), PT4.Cls.Sys0 N1 M1 (PT4.Per.XF (ξ y)) (C y)
  PT4.Per.Core.same : ∀ (y y' : Y) (i : ι) (τ : ℕ ⊕ Λ) (z : ℕ),
      ((C y i).F (PT4.Per.cv (ξ y) τ) ↑z < 0 ↔ (C y' i).F (PT4.Per.cv (ξ y') τ) ↑z < 0) ∧
        ((C y i).F (PT4.Per.cv (ξ y) τ) ↑z = 0 ↔ (C y' i).F (PT4.Per.cv (ξ y') τ) ↑z = 0)
  PT4.Per.Core.box : ∀ (y : Y) (i : ι) (τ : ℕ ⊕ Λ) (z : ℕ),
      (C y i).F (PT4.Per.cv (ξ y) τ) ↑z < 0 → 0 < PT4.Per.cv (ξ y) τ ∧ PT4.Per.cv (ξ y) τ ≤ ↑N1 - 1 ∧ 1 ≤ z ∧ z + 1 ≤ M1
  PT4.Per.Core.sep : ∀ (y : Y) (i j : ι) (τ τ' : ℕ ⊕ Λ) (z z' : ℕ),
      (C y i).F (PT4.Per.cv (ξ y) τ) ↑z < 0 → (C y j).F (PT4.Per.cv (ξ y) τ') ↑z' < 0 → z ≤ z' + 1 → z' ≤ z + 1 → i = j
  PT4.Per.Core.inj : ∀ (y y' : Y), (∀ (a : Λ), ξ y a = ξ y' a) → y = y'
  PT4.Per.Core.rigid : ∀ (y : Y) (B : ℕ ⊕ Λ → ℝ × ℝ),
      (∀ m ≤ N1 + 100, B (Sum.inl m) = PT4.Arith.pt ↑m) →
        PT4.Per.Cvx N1 (ξ y) B →
          (∀ (i : ι), PT4.Per.CapOK M1 (C y i) (ξ y) B) → ∃ (y' : Y), ∀ (a : Λ), B (Sum.inr a) = PT4.Arith.pt (ξ y' a)
constructor:
  PT4.Per.Core.mk {Λ Y ι : Type} [Fintype Λ] {N1 M1 : ℕ} {pl : Λ → ℕ} {ξ : Y → Λ → ℝ} {C : Y → ι → PT4.Arith.Ell}
    (nm : PT4.Per.Names N1 pl ξ) (sys : ∀ (y : Y), PT4.Cls.Sys0 N1 M1 (PT4.Per.XF (ξ y)) (C y))
    (same :
      ∀ (y y' : Y) (i : ι) (τ : ℕ ⊕ Λ) (z : ℕ),
        ((C y i).F (PT4.Per.cv (ξ y) τ) ↑z < 0 ↔ (C y' i).F (PT4.Per.cv (ξ y') τ) ↑z < 0) ∧
          ((C y i).F (PT4.Per.cv (ξ y) τ) ↑z = 0 ↔ (C y' i).F (PT4.Per.cv (ξ y') τ) ↑z = 0))
    (box :
      ∀ (y : Y) (i : ι) (τ : ℕ ⊕ Λ) (z : ℕ),
        (C y i).F (PT4.Per.cv (ξ y) τ) ↑z < 0 →
          0 < PT4.Per.cv (ξ y) τ ∧ PT4.Per.cv (ξ y) τ ≤ ↑N1 - 1 ∧ 1 ≤ z ∧ z + 1 ≤ M1)
    (sep :
      ∀ (y : Y) (i j : ι) (τ τ' : ℕ ⊕ Λ) (z z' : ℕ),
        (C y i).F (PT4.Per.cv (ξ y) τ) ↑z < 0 →
          (C y j).F (PT4.Per.cv (ξ y) τ') ↑z' < 0 → z ≤ z' + 1 → z' ≤ z + 1 → i = j)
    (inj : ∀ (y y' : Y), (∀ (a : Λ), ξ y a = ξ y' a) → y = y')
    (rigid :
      ∀ (y : Y) (B : ℕ ⊕ Λ → ℝ × ℝ),
        (∀ m ≤ N1 + 100, B (Sum.inl m) = PT4.Arith.pt ↑m) →
          PT4.Per.Cvx N1 (ξ y) B →
            (∀ (i : ι), PT4.Per.CapOK M1 (C y i) (ξ y) B) →
              ∃ (y' : Y), ∀ (a : Λ), B (Sum.inr a) = PT4.Arith.pt (ξ y' a)) :
    PT4.Per.Core N1 M1 pl ξ C
```

Uses: [`PT4.Arith.pt`](#def-pt4-arith-pt), [`PT4.Per.Names`](#def-pt4-per-names), [`PT4.Per.Cvx`](#def-pt4-per-cvx), [`PT4.Cls.Sys0`](#def-pt4-cls-sys0), [`PT4.Per.XF`](#def-pt4-per-xf), [`PT4.Per.CapOK`](#def-pt4-per-capok), [`PT4.Arith.Ell.F`](#def-pt4-arith-ell-f), [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.Per.cv`](#def-pt4-per-cv).

### File `Library/Polytopes/TwoMirrors.lean`

<a id="def-pt4-w10-ren"></a>
**`PT4.W10.ren`** (line 57). The realization w o s.

```lean
def PT4.W10.ren : {V : Type} →
  {d : ℕ} → {v : V → Fin d → ℝ} → {s : V ≃ V} → PU6.IsCombIso v v s → PT4.G.Real v → PT4.G.Real v :=
fun {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {s : V ≃ V} (hs : PU6.IsCombIso v v s) (w : PT4.G.Real v) ↦
  ⟨fun (i : V) ↦ ↑w (s i), PT4.W10.ren._proof_1 hs w⟩
```

Uses: [`PU6.IsCombIso`](#def-pu6-iscombiso), [`PT4.G.Real`](#def-pt4-g-real), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-pt4-w10-act"></a>
**`PT4.W10.act`** (line 66). The action on the classes.

```lean
def PT4.W10.act : {V : Type} →
  {d : ℕ} → {v : V → Fin d → ℝ} → {s : V ≃ V} → PU6.IsCombIso v v s → PT4.G.Cls v → PT4.G.Cls v :=
fun {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {s : V ≃ V} (hs : PU6.IsCombIso v v s) ↦
  Quotient.lift (fun (w : PT4.G.Real v) ↦ PT4.G.cl (PT4.W10.ren hs w)) (PT4.W10.act._proof_1 hs)
```

Uses: [`PU6.IsCombIso`](#def-pu6-iscombiso), [`PT4.G.Real`](#def-pt4-g-real), [`PT4.G.setoid`](#def-pt4-g-setoid), [`PT4.G.Cls`](#def-pt4-g-cls), [`PT4.W10.ren`](#def-pt4-w10-ren), [`PT4.G.cl`](#def-pt4-g-cl).

### File `Library/RestrictNoNames/Free.lean`

<a id="def-pt4-g-insttopologicalspacecls0"></a>
**`PT4.G.instTopologicalSpaceCls0`** (line 36). The topology of the space of the classes without names: the quotient topology.

```lean
@[instance_reducible] def PT4.G.instTopologicalSpaceCls0 : {V : Type} →
  {d : ℕ} → (v : V → Fin d → ℝ) → TopologicalSpace (PT4.G.Cls0 v) :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  { IsOpen := PT4.G.instTopologicalSpaceCls0._aux_1 v, isOpen_univ := PT4.G.instTopologicalSpaceCls0._proof_3 v,
    isOpen_inter := PT4.G.instTopologicalSpaceCls0._proof_4 v,
    isOpen_sUnion := PT4.G.instTopologicalSpaceCls0._proof_5 v }
```

Uses: [`PT4.G.Cls0`](#def-pt4-g-cls0).

<a id="def-pt4-g-cl0"></a>
**`PT4.G.cl0`** (line 38). The class without names.

```lean
def PT4.G.cl0 : {V : Type} → {d : ℕ} → {v : V → Fin d → ℝ} → PT4.G.Real v → PT4.G.Cls0 v :=
fun {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : PT4.G.Real v) ↦ ⟦w⟧
```

Uses: [`PT4.G.Cls0`](#def-pt4-g-cls0), [`PT4.G.Real`](#def-pt4-g-real), [`PT4.G.setoid0`](#def-pt4-g-setoid0).

### File `Library/Restriction/Defs.lean`

<a id="def-pt4-g-real"></a>
**`PT4.G.Real`** (line 85). The realizations, with the names V, of the type of v.

```lean
def PT4.G.Real : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Type :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  { w : V → Fin d → ℝ // PU6.IsPolytope w ∧ PU6.IsCombIso v w (Equiv.refl V) }
```

Uses: [`PU6.IsCombIso`](#def-pu6-iscombiso), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-pt4-g-insttopologicalspacereal"></a>
**`PT4.G.instTopologicalSpaceReal`** (line 88). The topology of the space of the realizations: the subspace topology of the lists of points.

```lean
@[instance_reducible] def PT4.G.instTopologicalSpaceReal : {V : Type} →
  {d : ℕ} → (v : V → Fin d → ℝ) → TopologicalSpace (PT4.G.Real v) :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  { IsOpen := PT4.G.instTopologicalSpaceReal._aux_1 v, isOpen_univ := PT4.G.instTopologicalSpaceReal._proof_3 v,
    isOpen_inter := PT4.G.instTopologicalSpaceReal._proof_4 v,
    isOpen_sUnion := PT4.G.instTopologicalSpaceReal._proof_5 v }
```

Uses: [`PT4.G.Real`](#def-pt4-g-real).

<a id="def-pt4-g-setoid"></a>
**`PT4.G.setoid`** (line 127). Projectively equivalent with names.

```lean
def PT4.G.setoid : {V : Type} → {d : ℕ} → (v : V → Fin d → ℝ) → Setoid (PT4.G.Real v) :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  { r := fun (w w' : PT4.G.Real v) ↦ PU6.IsProjIso (↑w) (↑w') (Equiv.refl V), iseqv := PT4.G.setoid._proof_1 v }
```

Uses: [`PU6.IsCombIso`](#def-pu6-iscombiso), [`PT4.G.Real`](#def-pt4-g-real), [`PU6.IsProjIso`](#def-pu6-isprojiso), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-pt4-g-cls"></a>
**`PT4.G.Cls`** (line 132). M(v): the space of the projective classes with names, with the quotient topology.

```lean
def PT4.G.Cls : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Type :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦ Quotient (PT4.G.setoid v)
```

Uses: [`PT4.G.Real`](#def-pt4-g-real), [`PT4.G.setoid`](#def-pt4-g-setoid).

<a id="def-pt4-g-insttopologicalspacecls"></a>
**`PT4.G.instTopologicalSpaceCls`** (line 135). The topology of the space of the classes with names: the quotient topology.

```lean
@[instance_reducible] def PT4.G.instTopologicalSpaceCls : {V : Type} →
  {d : ℕ} → (v : V → Fin d → ℝ) → TopologicalSpace (PT4.G.Cls v) :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  { IsOpen := PT4.G.instTopologicalSpaceCls._aux_1 v, isOpen_univ := PT4.G.instTopologicalSpaceCls._proof_3 v,
    isOpen_inter := PT4.G.instTopologicalSpaceCls._proof_4 v,
    isOpen_sUnion := PT4.G.instTopologicalSpaceCls._proof_5 v }
```

Uses: [`PT4.G.Cls`](#def-pt4-g-cls).

<a id="def-pt4-g-cl"></a>
**`PT4.G.cl`** (line 137). The class of a realization.

```lean
def PT4.G.cl : {V : Type} → {d : ℕ} → {v : V → Fin d → ℝ} → PT4.G.Real v → PT4.G.Cls v :=
fun {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : PT4.G.Real v) ↦ ⟦w⟧
```

Uses: [`PT4.G.Real`](#def-pt4-g-real), [`PT4.G.setoid`](#def-pt4-g-setoid), [`PT4.G.Cls`](#def-pt4-g-cls).

<a id="def-pt4-g-setoid0"></a>
**`PT4.G.setoid0`** (line 140). Projectively equivalent by any bijection of the vertices.

```lean
def PT4.G.setoid0 : {V : Type} → {d : ℕ} → (v : V → Fin d → ℝ) → Setoid (PT4.G.Real v) :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  { r := fun (w w' : PT4.G.Real v) ↦ PU6.ProjEquiv ↑w ↑w', iseqv := PT4.G.setoid0._proof_1 v }
```

Uses: [`PU6.IsCombIso`](#def-pu6-iscombiso), [`PT4.G.Real`](#def-pt4-g-real), [`PU6.ProjEquiv`](#def-pu6-projequiv), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-pt4-g-cls0"></a>
**`PT4.G.Cls0`** (line 145). M'(v): the classes with the names forgotten.

```lean
def PT4.G.Cls0 : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Type :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦ Quotient (PT4.G.setoid0 v)
```

Uses: [`PT4.G.Real`](#def-pt4-g-real), [`PT4.G.setoid0`](#def-pt4-g-setoid0).

<a id="def-pt4-g-faceas"></a>
**`PT4.G.FaceAs`** (line 186). The points w (e i) are the vertices of one face of w, and a projective map carries G to this face, vertex by vertex.

```lean
def PT4.G.FaceAs : {I V : Type} → {r d : ℕ} → (I → Fin r → ℝ) → (V → Fin d → ℝ) → (I → V) → Prop :=
fun {I V : Type} {r d : ℕ} (G : I → Fin r → ℝ) (w : V → Fin d → ℝ) (e : I → V) ↦
  Function.Injective e ∧
    PU6.IsFace w (Set.range e) ∧
      ∃ (φ : ℝ × (Fin r → ℝ) →ₗ[ℝ] ℝ × (Fin d → ℝ)) (c : I → ℝ),
        Function.Injective ⇑φ ∧ ∀ (i : I), 0 < c i ∧ φ (1, G i) = c i • (1, w (e i))
```

Uses: [`PU6.IsFace`](#def-pu6-isface).

<a id="def-pt4-g-basic"></a>
**`PT4.G.Basic`** (line 247). S is the set of the real solutions of finitely many polynomial equations and strict inequalities with rational coefficients.

```lean
def PT4.G.Basic : {ν : Type} → Set (ν → ℝ) → Prop :=
fun {ν : Type} (S : Set (ν → ℝ)) ↦
  ∃ (E : Finset (MvPolynomial ν ℚ)) (P : Finset (MvPolynomial ν ℚ)),
    S = {x : ν → ℝ | (∀ f ∈ E, (MvPolynomial.aeval x) f = 0) ∧ ∀ f ∈ P, 0 < (MvPolynomial.aeval x) f}
```

<a id="def-pt4-g-reg"></a>
**`PT4.G.Reg`** (line 251). f is one quotient of two polynomials over ℚ in the coordinates co, and the denominator has no zero.

```lean
def PT4.G.Reg : {X ν : Type} → (X → ν → ℝ) → (X → ℝ) → Prop :=
fun {X ν : Type} (co : X → ν → ℝ) (f : X → ℝ) ↦
  ∃ (p : MvPolynomial ν ℚ) (q : MvPolynomial ν ℚ),
    ∀ (x : X), (MvPolynomial.aeval (co x)) q ≠ 0 ∧ f x = (MvPolynomial.aeval (co x)) p / (MvPolynomial.aeval (co x)) q
```

<a id="def-pt4-g-apart"></a>
**`PT4.G.Apart`** (line 290). The marked faces have no common vertex.

```lean
def PT4.G.Apart : {V J : Type} → {I : J → Type} → ((j : J) → I j → V) → Prop :=
fun {V J : Type} {I : J → Type} (e : (j : J) → I j → V) ↦
  ∀ (i j : J), i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))
```

### File `Library/SemialgProj/Def.lean`

<a id="def-pt4-sa-semialg"></a>
**`PT4.Sa.SemiAlg`** (line 44). S is semialgebraic over ℚ: a finite union of basic sets.

```lean
def PT4.Sa.SemiAlg : {ν : Type} → Set (ν → ℝ) → Prop :=
fun {ν : Type} (S : Set (ν → ℝ)) ↦ ∃ (F : Set (Set (ν → ℝ))), F.Finite ∧ (∀ B ∈ F, PT4.G.Basic B) ∧ S = ⋃₀ F
```

Uses: [`PT4.G.Basic`](#def-pt4-g-basic).

### File `Library/SpacesWithoutNames/Main.lean`

<a id="def-pt4-cor-cx"></a>
**`PT4.Cor.Cx`** (line 39). A finite simplicial complex on the names ι.

```lean
def PT4.Cor.Cx : {ι : Type} → Set (Finset ι) → Prop :=
fun {ι : Type} (K : Set (Finset ι)) ↦ ∀ F ∈ K, F.Nonempty ∧ ∀ F' ⊆ F, F'.Nonempty → F' ∈ K
```

<a id="def-pt4-cor-sp"></a>
**`PT4.Cor.Sp`** (line 43). The space of K.

```lean
def PT4.Cor.Sp : {ι : Type} → [Fintype ι] → Set (Finset ι) → Set (ι → ℝ) :=
fun {ι : Type} [Fintype ι] (K : Set (Finset ι)) ↦
  {x : ι → ℝ | (∀ (i : ι), 0 ≤ x i) ∧ ∑ i : ι, x i = 1 ∧ ∃ F ∈ K, ∀ (i : ι), i ∈ F ↔ x i ≠ 0}
```

<a id="def-pt4-cor-ce"></a>
**`PT4.Cor.cE`** (line 77). The equations: the sum is 1, and the product over each set outside K is 0.

```lean
def PT4.Cor.cE : {ι : Type} → [Fintype ι] → Set (Finset ι) → Finset (MvPolynomial ι ℚ) :=
fun {ι : Type} [Fintype ι] (K : Set (Finset ι)) ↦
  insert (∑ i : ι, MvPolynomial.X i - 1)
    (Finset.image (fun (F : Finset ι) ↦ ∏ i ∈ F, MvPolynomial.X i) {F : Finset ι | F.Nonempty ∧ F ∉ K})
```

<a id="def-pt4-cor-cg"></a>
**`PT4.Cor.cg`** (line 80). The n weak inequalities.

```lean
def PT4.Cor.cg : {ι : Type} → [Fintype ι] → (n : ℕ) → Fin n → MvPolynomial ι ℚ :=
fun {ι : Type} [Fintype ι] (n : ℕ) (j : Fin n) ↦
  ∑ t ∈ Finset.powersetCard (↑j + 2) Finset.univ, ∏ i ∈ t, MvPolynomial.X i
```

<a id="def-pt4-cor-cp"></a>
**`PT4.Cor.cP`** (line 84). The strict inequality.

```lean
def PT4.Cor.cP : {ι : Type} → [Fintype ι] → Set (Finset ι) → Set (Finset ι) → Finset (MvPolynomial ι ℚ) :=
fun {ι : Type} [Fintype ι] (K L : Set (Finset ι)) ↦ {∑ F : Finset ι with F ∈ K ∧ F ∉ L, ∏ i ∈ F, MvPolynomial.X i ^ 2}
```

### File `Library/SpacesWithoutNames/WeakInequalities.lean`

<a id="def-pt4-cor-sg"></a>
**`PT4.Cor.sg`** (line 39). The signs as diagonal matrices.

```lean
def PT4.Cor.sg : (n : ℕ) → (Fin n → ℤˣ) →* PT4.Abs.Ed n ≃ₗᵢ[ℝ] PT4.Abs.Ed n :=
fun (n : ℕ) ↦
  {
    toFun := fun (u : Fin n → ℤˣ) ↦
      { toFun := fun (x : PT4.Abs.Ed n) ↦ WithLp.toLp 2 fun (i : Fin n) ↦ ↑↑(u i) * x.ofLp i,
        map_add' := PT4.Cor.sg._proof_2 n u, map_smul' := PT4.Cor.sg._proof_3 n u,
        invFun := fun (x : PT4.Abs.Ed n) ↦ WithLp.toLp 2 fun (i : Fin n) ↦ ↑↑(u i) * x.ofLp i,
        left_inv := PT4.Cor.sg._proof_4 n u, right_inv := PT4.Cor.sg._proof_4 n u,
        norm_map' := PT4.Cor.sg._proof_5 n u },
    map_one' := PT4.Cor.sg._proof_10 n, map_mul' := PT4.Cor.sg._proof_15 n }
```

Uses: [`PT4.Abs.Ed`](#def-pt4-abs-ed).

<a id="def-pt4-cor-sol"></a>
**`PT4.Cor.Sol`** (line 96). The solutions of equations, k weak inequalities and strict inequalities over Q.

```lean
def PT4.Cor.Sol : {ν : Type} →
  {k : ℕ} → Finset (MvPolynomial ν ℚ) → (Fin k → MvPolynomial ν ℚ) → Finset (MvPolynomial ν ℚ) → Set (ν → ℝ) :=
fun {ν : Type} {k : ℕ} (E : Finset (MvPolynomial ν ℚ)) (g : Fin k → MvPolynomial ν ℚ) (P : Finset (MvPolynomial ν ℚ)) ↦
  {x : ν → ℝ |
    (∀ f ∈ E, (MvPolynomial.aeval x) f = 0) ∧
      (∀ (j : Fin k), 0 ≤ (MvPolynomial.aeval x) (g j)) ∧ ∀ h ∈ P, 0 < (MvPolynomial.aeval x) h}
```

### File `Library/SymmetryExactAnyDim/Frame.lean`

<a id="def-pt4-syd-sh"></a>
**`PT4.Syd.sh`** (line 48). The group on the corners.

```lean
def PT4.Syd.sh : {G Q : Type} → [Group G] → G → G × Q → G × Q :=
fun {G Q : Type} [Group G] (g : G) (v : G × Q) ↦ (g * v.1, v.2)
```

### File `Library/SymmetryExactAnyDim/RigidClause.lean`

<a id="def-pt4-syd-cv"></a>
**`PT4.Syd.cv`** (line 57). The vectors of a configuration.

```lean
def PT4.Syd.cv : {m : ℕ} →
  {K U A W : Type} →
    (K → U → PT4.Dm.EV m) →
      (A → K) → (A → PT4.Dm.EV m ≃ₗ[ℝ] PT4.Dm.EV m) → (W → PT4.Dm.EV m) → A × U ⊕ W → PT4.Dm.EV m :=
fun {m : ℕ} {K U A W : Type} (x : K → U → PT4.Dm.EV m) (y : A → K) (M : A → PT4.Dm.EV m ≃ₗ[ℝ] PT4.Dm.EV m)
    (z : W → PT4.Dm.EV m) ↦
  Sum.elim (fun (p : A × U) ↦ (M p.1) (x (y p.1) p.2)) z
```

Uses: [`PT4.Dm.EV`](#def-pt4-dm-ev).

<a id="def-pt4-syd-cf"></a>
**`PT4.Syd.Cf`** (line 60). A configuration of copies of hosts and further vectors.

```lean
structure PT4.Syd.Cf {m : ℕ} {K U S A W : Type} (x : K → U → PT4.Dm.EV m) (f : K → S → PT4.Dm.EV m) (y : A → K)
  (M : A → PT4.Dm.EV m ≃ₗ[ℝ] PT4.Dm.EV m) (z : W → PT4.Dm.EV m) : Prop
number of parameters: 11
fields:
  PT4.Syd.Cf.ext : ∀ (v : A × U ⊕ W),
      ∃ (φ : PT4.Dm.EV m), φ ⬝ᵥ PT4.Syd.cv x y M z v = 0 ∧ ∀ (v' : A × U ⊕ W), v' ≠ v → 0 < φ ⬝ᵥ PT4.Syd.cv x y M z v'
  PT4.Syd.Cf.hid : ∀ (a : A) (s : S) (v : A × U ⊕ W),
      (∀ (u : U), v ≠ Sum.inl (a, u)) → 0 < f (y a) s ⬝ᵥ (M a).symm (PT4.Syd.cv x y M z v)
constructor:
  PT4.Syd.Cf.mk {m : ℕ} {K U S A W : Type} {x : K → U → PT4.Dm.EV m} {f : K → S → PT4.Dm.EV m} {y : A → K}
    {M : A → PT4.Dm.EV m ≃ₗ[ℝ] PT4.Dm.EV m} {z : W → PT4.Dm.EV m}
    (ext :
      ∀ (v : A × U ⊕ W),
        ∃ (φ : PT4.Dm.EV m),
          φ ⬝ᵥ PT4.Syd.cv x y M z v = 0 ∧ ∀ (v' : A × U ⊕ W), v' ≠ v → 0 < φ ⬝ᵥ PT4.Syd.cv x y M z v')
    (hid :
      ∀ (a : A) (s : S) (v : A × U ⊕ W),
        (∀ (u : U), v ≠ Sum.inl (a, u)) → 0 < f (y a) s ⬝ᵥ (M a).symm (PT4.Syd.cv x y M z v)) :
    PT4.Syd.Cf x f y M z
```

Uses: [`PT4.Dm.EV`](#def-pt4-dm-ev), [`PT4.Syd.cv`](#def-pt4-syd-cv).

<a id="def-pt4-syd-rigc"></a>
**`PT4.Syd.RigC`** (line 65). A host is rigid beside at most k copies of its family and B further vectors.

```lean
def PT4.Syd.RigC : {m : ℕ} → {K U S : Type} → (K → U → PT4.Dm.EV m) → (K → S → PT4.Dm.EV m) → ℕ → ℕ → Prop :=
fun {m : ℕ} {K U S : Type} (x : K → U → PT4.Dm.EV m) (f : K → S → PT4.Dm.EV m) (B k : ℕ) ↦
  ∀ (A W : Type) [inst : Fintype A] [inst_1 : Fintype W],
    Fintype.card A ≤ k →
      Fintype.card W ≤ B →
        ∀ (y y' : A → K) (M M' : A → PT4.Dm.EV m ≃ₗ[ℝ] PT4.Dm.EV m) (z z' : W → PT4.Dm.EV m),
          PT4.Syd.Cf x f y M z →
            PT4.Syd.Cf x f y' M' z' →
              ∀ (Φ : PT4.Dm.EV m ≃ₗ[ℝ] PT4.Dm.EV m) (σ : A × U ⊕ W ≃ A × U ⊕ W) (l : A × U ⊕ W → ℝ),
                (∀ (v : A × U ⊕ W), 0 < l v ∧ Φ (PT4.Syd.cv x y M z v) = l v • PT4.Syd.cv x y' M' z' (σ v)) →
                  ∀ (a : A),
                    ∃ (a' : A), y a = y' a' ∧ ∃ (c : ℝ), 0 < c ∧ ∀ (e : PT4.Dm.EV m), Φ ((M a) e) = c • (M' a') e
```

Uses: [`PT4.Dm.EV`](#def-pt4-dm-ev), [`PT4.Syd.cv`](#def-pt4-syd-cv), [`PT4.Syd.Cf`](#def-pt4-syd-cf).

<a id="def-pt4-syd-fservede"></a>
**`PT4.Syd.FServedE`** (line 107). `FServedR` with one more property of the host.

```lean
def PT4.Syd.FServedE : {m : ℕ} →
  {s : Type} →
    (E H : Finset (MvPolynomial s ℚ)) →
      ℕ →
        {I : Type} →
          [Fintype I] →
            (↑(PT4.Ari.Basic E H) → PT4.Dm.EV m) →
              (↑(PT4.Ari.Basic E H) → I → PT4.Dm.EV m) →
                ((U S : Type) →
                    Fintype U →
                      (↑(PT4.Ari.Basic E H) → U → PT4.Dm.EV m) → (↑(PT4.Ari.Basic E H) → S → PT4.Dm.EV m) → Prop) →
                  Prop :=
fun {m : ℕ} {s : Type} (E H : Finset (MvPolynomial s ℚ)) (N : ℕ) {I : Type} [Fintype I]
    (h : ↑(PT4.Ari.Basic E H) → PT4.Dm.EV m) (p : ↑(PT4.Ari.Basic E H) → I → PT4.Dm.EV m)
    (Ex :
      (U S : Type) →
        Fintype U → (↑(PT4.Ari.Basic E H) → U → PT4.Dm.EV m) → (↑(PT4.Ari.Basic E H) → S → PT4.Dm.EV m) → Prop) ↦
  ∃ (U : Type) (S : Type) (fU : Fintype U) (x : Fintype S) (x_1 : ↑(PT4.Ari.Basic E H) → U → PT4.Dm.EV m) (f :
    ↑(PT4.Ari.Basic E H) → S → PT4.Dm.EV m) (Z : Option I ⊕ S → U → Prop),
    N ≤ Fintype.card U ∧
      (∀ (y : ↑(PT4.Ari.Basic E H)), PT4.Dm.Pol (x_1 y) (PT4.Dm.fct (h y) (p y) (f y))) ∧
        (∀ (y : ↑(PT4.Ari.Basic E H)) (g : Option I ⊕ S) (u : U),
            PT4.Dm.fct (h y) (p y) (f y) g ⬝ᵥ x_1 y u = 0 ↔ Z g u) ∧
          (∀ (y : ↑(PT4.Ari.Basic E H)) (z : Fin m → ℝ),
              h y ⬝ᵥ z = 0 → (∀ (e : I), 0 ≤ p y e ⬝ᵥ z) → ∀ (σ : S), 0 ≤ f y σ ⬝ᵥ z) ∧
            (∀ (u u' : U),
                Z (Sum.inl none) u → (∀ (e : I), Z (Sum.inl (some e)) u → Z (Sum.inl (some e)) u') → u' = u) ∧
              (∀ (u : U),
                  ∃ (κ : ↑(PT4.Ari.Basic E H) → ℝ),
                    (∀ (y : ↑(PT4.Ari.Basic E H)), 0 < κ y) ∧
                      ∀ (a : Fin m), PT4.Fp.Reg E H fun (y : ↑(PT4.Ari.Basic E H)) ↦ κ y * x_1 y u a) ∧
                (∀ (w : U → PT4.Dm.EV m) (t : S → PT4.Dm.EV m),
                    (∀ (σ : S) (u : U), 0 ≤ t σ ⬝ᵥ w u ∧ (t σ ⬝ᵥ w u = 0 ↔ Z (Sum.inr σ) u)) →
                      ∃ (y : ↑(PT4.Ari.Basic E H)) (Ψ : PT4.Dm.EV m ≃ₗ[ℝ] PT4.Dm.EV m) (c : U → ℝ),
                        (∀ (u : U), 0 < c u ∧ w u = c u • Ψ (x_1 y u)) ∧
                          ∀ (L : Subfield ℝ), (∀ (u : U) (a : Fin m), w u a ∈ L) → ∀ (i : s), ↑y i ∈ L) ∧
                  Ex U S fU x_1 f
```

Uses: [`PT4.Ari.Basic`](#def-pt4-ari-basic), [`PT4.Fp.Reg`](#def-pt4-fp-reg), [`PT4.Dm.EV`](#def-pt4-dm-ev), [`PT4.Dm.Pol`](#def-pt4-dm-pol), [`PT4.Dm.fct`](#def-pt4-dm-fct).

<a id="def-pt4-syd-fservedg"></a>
**`PT4.Syd.FServedG`** (line 119). The served family with the switch b for the clause RigC.

```lean
def PT4.Syd.FServedG : Prop →
  ℕ →
    ℕ →
      {m : ℕ} →
        {s : Type} →
          (E H : Finset (MvPolynomial s ℚ)) →
            ℕ →
              {I : Type} →
                [Fintype I] → (↑(PT4.Ari.Basic E H) → PT4.Dm.EV m) → (↑(PT4.Ari.Basic E H) → I → PT4.Dm.EV m) → Prop :=
fun (b : Prop) (B k : ℕ) {m : ℕ} {s : Type} (E H : Finset (MvPolynomial s ℚ)) (N : ℕ) {I : Type} [Fintype I]
    (h : ↑(PT4.Ari.Basic E H) → PT4.Dm.EV m) (p : ↑(PT4.Ari.Basic E H) → I → PT4.Dm.EV m) ↦
  PT4.Syd.FServedE E H N h p
    fun (x x_1 : Type) (x_2 : Fintype x) (x_3 : ↑(PT4.Ari.Basic E H) → x → PT4.Dm.EV m)
      (f : ↑(PT4.Ari.Basic E H) → x_1 → PT4.Dm.EV m) ↦
    b → PT4.Syd.RigC x_3 f B k
```

Uses: [`PT4.Ari.Basic`](#def-pt4-ari-basic), [`PT4.Dm.EV`](#def-pt4-dm-ev), [`PT4.Syd.FServedE`](#def-pt4-syd-fservede), [`PT4.Syd.RigC`](#def-pt4-syd-rigc).

### File `Library/SymmetryExactAnyDim/Statement.lean`

<a id="def-pt4-syd-geo"></a>
**`PT4.Syd.Geo`** (line 50). (d): realizations in all classes that the given isometries permute.

```lean
def PT4.Syd.Geo : {G : Type} →
  [inst : Group G] →
    {d : ℕ} →
      (G →* PT4.Abs.Ed d ≃ₗᵢ[ℝ] PT4.Abs.Ed d) →
        (S : Type) →
          [inst_1 : TopologicalSpace S] →
            [MulAction G S] → {V : Type} → (v : V → Fin d → ℝ) → (G → Equiv.Perm V) → PT4.G.Cls v ≃ₜ S → Prop :=
fun {G : Type} [Group G] {d : ℕ} (ρ : G →* PT4.Abs.Ed d ≃ₗᵢ[ℝ] PT4.Abs.Ed d) (S : Type) [TopologicalSpace S]
    [MulAction G S] {V : Type} (v : V → Fin d → ℝ) (s : G → Equiv.Perm V) (Θ : PT4.G.Cls v ≃ₜ S) ↦
  ∃ (W : S → PT4.G.Real v),
    Continuous W ∧
      (∀ (y : S), Θ (PT4.G.cl (W y)) = y) ∧
        ∀ (g : G) (y : S) (a : V), (ρ g) (PT4.Syd.pE (↑(W y) a)) = PT4.Syd.pE (↑(W (g • y)) ((s g) a))
```

Uses: [`PT4.Abs.Ed`](#def-pt4-abs-ed), [`PU6.IsCombIso`](#def-pu6-iscombiso), [`PT4.G.Real`](#def-pt4-g-real), [`PT4.G.instTopologicalSpaceCls`](#def-pt4-g-insttopologicalspacecls), [`PT4.G.Cls`](#def-pt4-g-cls), [`PT4.G.cl`](#def-pt4-g-cl), [`PT4.G.instTopologicalSpaceReal`](#def-pt4-g-insttopologicalspacereal), [`PT4.Syd.pE`](#def-pt4-syd-pe), [`PU6.IsPolytope`](#def-pu6-ispolytope).

### File `Library/SymmetryNoMirror/Defs.lean`

<a id="def-pt4-equi-basicmap"></a>
**`PT4.Equi.BasicMap`** (line 48). (1.5): a continuous map f on S is basic if, with further continuous coordinates e, its graph is a basic set over Q.

```lean
def PT4.Equi.BasicMap : {ν μ : Type} → {S : Set (ν → ℝ)} → (↑S → μ → ℝ) → Prop :=
fun {ν μ : Type} {S : Set (ν → ℝ)} (f : ↑S → μ → ℝ) ↦
  Continuous f ∧
    ∃ (κ : Type) (_ : Finite κ) (e : ↑S → κ → ℝ),
      Continuous e ∧ PT4.G.Basic (Set.range fun (y : ↑S) ↦ Sum.elim (↑y) (Sum.elim (e y) (f y)))
```

Uses: [`PT4.G.Basic`](#def-pt4-g-basic).

### File `Library/TwoPolygonsJoint/Defs.lean`

<a id="def-pt4-jc-qpj"></a>
**`PT4.Jc.QPJ`** (line 64). The names of the forms at a corner of dimension D + 1: at the axis ax a (the edge number a) the D other forms.

```lean
structure PT4.Jc.QPJ {D : ℕ} {J : Type} (ax : J → Fin (D + 1)) (q : J → Fin D → Fin (D + 1)) : Prop
number of parameters: 4
fields:
  PT4.Jc.QPJ.axi : Function.Injective ax
  PT4.Jc.QPJ.inj : ∀ (a : J), Function.Injective (q a)
  PT4.Jc.QPJ.ne : ∀ (a : J) (i : Fin D), q a i ≠ ax a
constructor:
  PT4.Jc.QPJ.mk {D : ℕ} {J : Type} {ax : J → Fin (D + 1)} {q : J → Fin D → Fin (D + 1)} (axi : Function.Injective ax)
    (inj : ∀ (a : J), Function.Injective (q a)) (ne : ∀ (a : J) (i : Fin D), q a i ≠ ax a) : PT4.Jc.QPJ ax q
```

<a id="def-pt4-jc-edg"></a>
**`PT4.Jc.Edg`** (line 83). The edge graph of the vertices in G, read from the table.

```lean
def PT4.Jc.Edg : {A G Φ : Type} → (Φ → A ⊕ G → Prop) → G → G → Prop :=
fun {A G Φ : Type} (Z : Φ → A ⊕ G → Prop) (g g' : G) ↦
  g ≠ g' ∧ ∀ (u : A ⊕ G), (∀ (f : Φ), Z f (Sum.inr g) → Z f (Sum.inr g') → Z f u) → u = Sum.inr g ∨ u = Sum.inr g'
```

<a id="def-pt4-jc-topfam"></a>
**`PT4.Jc.TopFam`** (line 86). A family over S of (D+1)-polytopes with one table: x the vertices, l the facet forms; G is the set V_0 with (P1), (P2), (P3), A the other vertices.

```lean
structure PT4.Jc.TopFam {s : Type} {D : ℕ} (E H : Finset (MvPolynomial s ℚ)) {A G Φ : Type} [Fintype A] [Fintype G]
  [Fintype Φ] (x : ↑(PT4.Ari.Basic E H) → A ⊕ G → PT4.Dm.EV (D + 2)) (l : ↑(PT4.Ari.Basic E H) → Φ → PT4.Dm.EV (D + 2))
  (Z : Φ → A ⊕ G → Prop) : Prop
number of parameters: 13
fields:
  PT4.Jc.TopFam.pol : ∀ (y : ↑(PT4.Ari.Basic E H)), PT4.Dm.Pol (x y) (l y)
  PT4.Jc.TopFam.tab : ∀ (y : ↑(PT4.Ari.Basic E H)) (f : Φ) (v : A ⊕ G), l y f ⬝ᵥ x y v = 0 ↔ Z f v
  PT4.Jc.TopFam.xr : ∀ (v : A ⊕ G) (a : Fin (D + 2)), PT4.Fp.Reg E H fun (y : ↑(PT4.Ari.Basic E H)) ↦ x y v a
  PT4.Jc.TopFam.lr : ∀ (f : Φ) (a : Fin (D + 2)), PT4.Fp.Reg E H fun (y : ↑(PT4.Ari.Basic E H)) ↦ l y f a
  PT4.Jc.TopFam.P1 : ∀ (g : G), Nat.card { f : Φ // Z f (Sum.inr g) } = D + 1
  PT4.Jc.TopFam.P2 : (∀ (g g' : G), Relation.ReflTransGen (PT4.Jc.Edg Z) g g') ∧ ∃ (g : G) (g' : G), PT4.Jc.Edg Z g g'
  PT4.Jc.TopFam.P3 : ∀ (y : ↑(PT4.Ari.Basic E H)) (a : A) (z : Fin (D + 2) → ℝ),
      (∀ (f : Φ), Z f (Sum.inl a) → (∃ (g : G), Z f (Sum.inr g)) → l y f ⬝ᵥ z = 0) → ∃ (c : ℝ), z = c • x y (Sum.inl a)
constructor:
  PT4.Jc.TopFam.mk {s : Type} {D : ℕ} {E H : Finset (MvPolynomial s ℚ)} {A G Φ : Type} [Fintype A] [Fintype G]
    [Fintype Φ] {x : ↑(PT4.Ari.Basic E H) → A ⊕ G → PT4.Dm.EV (D + 2)}
    {l : ↑(PT4.Ari.Basic E H) → Φ → PT4.Dm.EV (D + 2)} {Z : Φ → A ⊕ G → Prop}
    (pol : ∀ (y : ↑(PT4.Ari.Basic E H)), PT4.Dm.Pol (x y) (l y))
    (tab : ∀ (y : ↑(PT4.Ari.Basic E H)) (f : Φ) (v : A ⊕ G), l y f ⬝ᵥ x y v = 0 ↔ Z f v)
    (xr : ∀ (v : A ⊕ G) (a : Fin (D + 2)), PT4.Fp.Reg E H fun (y : ↑(PT4.Ari.Basic E H)) ↦ x y v a)
    (lr : ∀ (f : Φ) (a : Fin (D + 2)), PT4.Fp.Reg E H fun (y : ↑(PT4.Ari.Basic E H)) ↦ l y f a)
    (P1 : ∀ (g : G), Nat.card { f : Φ // Z f (Sum.inr g) } = D + 1)
    (P2 : (∀ (g g' : G), Relation.ReflTransGen (PT4.Jc.Edg Z) g g') ∧ ∃ (g : G) (g' : G), PT4.Jc.Edg Z g g')
    (P3 :
      ∀ (y : ↑(PT4.Ari.Basic E H)) (a : A) (z : Fin (D + 2) → ℝ),
        (∀ (f : Φ), Z f (Sum.inl a) → (∃ (g : G), Z f (Sum.inr g)) → l y f ⬝ᵥ z = 0) →
          ∃ (c : ℝ), z = c • x y (Sum.inl a)) :
    PT4.Jc.TopFam E H x l Z
```

Uses: [`PT4.Ari.Basic`](#def-pt4-ari-basic), [`PT4.Fp.Reg`](#def-pt4-fp-reg), [`PT4.Dm.EV`](#def-pt4-dm-ev), [`PT4.Dm.Pol`](#def-pt4-dm-pol), [`PT4.Jc.Edg`](#def-pt4-jc-edg).

### File `Library/TwoPolygonsJoint/GlueNames.lean`

<a id="def-pt4-jc-combj"></a>
**`PT4.Jc.CombJ`** (line 52). The names.

```lean
structure PT4.Jc.CombJ (D : ℕ) (G N L B : Type) (J : G → Type) : Type
number of parameters: 6
fields:
  PT4.Jc.CombJ.Hv : G → Fin (D + 1) → N
  PT4.Jc.CombJ.e0 : L → G
  PT4.Jc.CombJ.e1 : L → G
  PT4.Jc.CombJ.tri : L → Fin D → N
  PT4.Jc.CombJ.ed : (v : G) → J v → L
  PT4.Jc.CombJ.ax : (v : G) → J v → Fin (D + 1)
  PT4.Jc.CombJ.q : (v : G) → J v → Fin D → Fin (D + 1)
  PT4.Jc.CombJ.Zn : N → B → Prop
  PT4.Jc.CombJ.qt : ∀ (v : G) (a : J v) (i : Fin D), self.Hv v (self.q v a i) = self.tri (self.ed v a) i
  PT4.Jc.CombJ.qp : ∀ (v : G), PT4.Jc.QPJ (self.ax v) (self.q v)
  PT4.Jc.CombJ.ei : ∀ (v : G), Function.Injective (self.ed v)
  PT4.Jc.CombJ.hv : ∀ (v : G), Function.Injective (self.Hv v)
  PT4.Jc.CombJ.at0 : ∀ (l : L), ∃ (a : J (self.e0 l)), self.ed (self.e0 l) a = l
  PT4.Jc.CombJ.at1 : ∀ (l : L), ∃ (a : J (self.e1 l)), self.ed (self.e1 l) a = l
  PT4.Jc.CombJ.only : ∀ (l : L) (v : G),
      (∀ (i : Fin D), ∃ (m : Fin (D + 1)), self.Hv v m = self.tri l i) → v = self.e0 l ∨ v = self.e1 l
  PT4.Jc.CombJ.inj : ∀ (v w : G), (∀ (m : Fin (D + 1)), ∃ (m' : Fin (D + 1)), self.Hv w m' = self.Hv v m) → v = w
  PT4.Jc.CombJ.ne : ∀ (l : L), self.e0 l ≠ self.e1 l
  PT4.Jc.CombJ.bz : ∀ (l : L) (b : B), ∃ (i : Fin D), ¬self.Zn (self.tri l i) b
  PT4.Jc.CombJ.bv : ∀ (v : G) (b : B), ∃ (m : Fin (D + 1)), ¬self.Zn (self.Hv v m) b
  PT4.Jc.CombJ.fi : ∀ (b b' : B), (∀ (n : N), self.Zn n b → self.Zn n b') → b' = b
  PT4.Jc.CombJ.con : ∀ (v w : G),
      Relation.ReflTransGen (fun (v w : G) ↦ ∃ (l : L), v = self.e0 l ∧ w = self.e1 l ∨ v = self.e1 l ∧ w = self.e0 l) v
        w
constructor:
  PT4.Jc.CombJ.mk {D : ℕ} {G N L B : Type} {J : G → Type} (Hv : G → Fin (D + 1) → N) (e0 e1 : L → G)
    (tri : L → Fin D → N) (ed : (v : G) → J v → L) (ax : (v : G) → J v → Fin (D + 1))
    (q : (v : G) → J v → Fin D → Fin (D + 1)) (Zn : N → B → Prop)
    (qt : ∀ (v : G) (a : J v) (i : Fin D), Hv v (q v a i) = tri (ed v a) i) (qp : ∀ (v : G), PT4.Jc.QPJ (ax v) (q v))
    (ei : ∀ (v : G), Function.Injective (ed v)) (hv : ∀ (v : G), Function.Injective (Hv v))
    (at0 : ∀ (l : L), ∃ (a : J (e0 l)), ed (e0 l) a = l) (at1 : ∀ (l : L), ∃ (a : J (e1 l)), ed (e1 l) a = l)
    (only : ∀ (l : L) (v : G), (∀ (i : Fin D), ∃ (m : Fin (D + 1)), Hv v m = tri l i) → v = e0 l ∨ v = e1 l)
    (inj : ∀ (v w : G), (∀ (m : Fin (D + 1)), ∃ (m' : Fin (D + 1)), Hv w m' = Hv v m) → v = w)
    (ne : ∀ (l : L), e0 l ≠ e1 l) (bz : ∀ (l : L) (b : B), ∃ (i : Fin D), ¬Zn (tri l i) b)
    (bv : ∀ (v : G) (b : B), ∃ (m : Fin (D + 1)), ¬Zn (Hv v m) b)
    (fi : ∀ (b b' : B), (∀ (n : N), Zn n b → Zn n b') → b' = b)
    (con :
      ∀ (v w : G), Relation.ReflTransGen (fun (v w : G) ↦ ∃ (l : L), v = e0 l ∧ w = e1 l ∨ v = e1 l ∧ w = e0 l) v w) :
    PT4.Jc.CombJ D G N L B J
```

Uses: [`PT4.Jc.QPJ`](#def-pt4-jc-qpj).

<a id="def-pt4-jc-capj"></a>
**`PT4.Jc.capJ`** (line 93). The cap of a corner.

```lean
def PT4.Jc.capJ : {D : ℕ} →
  {G N L B : Type} →
    {J : G → Type} →
      PT4.Jc.CombJ D G N L B J → (N → PT4.Dm.EV (D + 2)) → PT4.Dm.EV (D + 2) → ℝ → G → PT4.Dm.EV (D + 2) :=
fun {D : ℕ} {G N L B : Type} {J : G → Type} (C : PT4.Jc.CombJ D G N L B J) (H : N → PT4.Dm.EV (D + 2))
    (s : PT4.Dm.EV (D + 2)) (e : ℝ) (v : G) ↦
  ∑ m : Fin (D + 1), H (C.Hv v m) - (40 * e) • s
```

Uses: [`PT4.Dm.EV`](#def-pt4-dm-ev), [`PT4.Jc.CombJ`](#def-pt4-jc-combj).

### File `NamelessShapes/AffineClasses.lean`

<a id="def-namelessshapes-reflections-affeq"></a>
**`NamelessShapes.Reflections.AffEq`** (line 78). Two realizations are affinely equivalent, with the names of the vertices.

```lean
def NamelessShapes.Reflections.AffEq : {V : Type} →
  {d : ℕ} →
    {v : V → Fin d → ℝ} → NamelessShapes.Challenge.Realization v → NamelessShapes.Challenge.Realization v → Prop :=
fun {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w w' : NamelessShapes.Challenge.Realization v) ↦
  ∃ (L : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ) (t : Fin d → ℝ), Function.Bijective ⇑L ∧ ∀ (a : V), ↑w' a = L (↑w a) + t
```

Uses: [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope).

<a id="def-namelessshapes-reflections-affinespace"></a>
**`NamelessShapes.Reflections.AffineSpace`** (line 81). The space of the affine classes of realizations, with names.

```lean
@[reducible] def NamelessShapes.Reflections.AffineSpace : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Type :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦ Quot NamelessShapes.Reflections.AffEq
```

Uses: [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Reflections.AffEq`](#def-namelessshapes-reflections-affeq).

### File `NamelessShapes/AffineClassesAll.lean`

<a id="def-namelessshapes-reflections-affinespace-sub0"></a>
**`NamelessShapes.Reflections.AffineSpace₀`** (line 36). The space of the realizations modulo all affine maps, without names.

```lean
@[reducible] def NamelessShapes.Reflections.AffineSpace₀ : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Type :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  Quot fun (w w' : NamelessShapes.Challenge.Realization v) ↦
    ∃ (σ : Equiv.Perm V) (L : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ) (t : Fin d → ℝ),
      Function.Bijective ⇑L ∧ ∀ (a : V), ↑w' (σ a) = L (↑w a) + t
```

Uses: [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope).

<a id="def-namelessshapes-reflections-pairorbits"></a>
**`NamelessShapes.Reflections.PairOrbits`** (line 40). `(S × ℝ^d)/G` with the action `h (y, u) = (h y, ρ(h) u)` and the quotient topology.

```lean
@[reducible] def NamelessShapes.Reflections.PairOrbits : {G : Type} →
  [inst : Group G] → {d : ℕ} → (G →* NamelessShapes.Challenge.O d) → (S : Type) → [MulAction G S] → Type :=
fun {G : Type} [Group G] {d : ℕ} (ρ : G →* NamelessShapes.Challenge.O d) (S : Type) [MulAction G S] ↦
  Quot fun (p q : S × EuclideanSpace ℝ (Fin d)) ↦ ∃ (h : G), q = (h • p.1, (ρ h) p.2)
```

Uses: [`NamelessShapes.Challenge.O`](VERIFY.md#def-namelessshapes-challenge-o).

### File `NamelessShapes/AutomorphismsFromSymmetries.lean`

<a id="def-namelessshapes-remarks-hasoneswap"></a>
**`NamelessShapes.Remarks.HasOneSwap`** (line 54). `P` is a `4`-polytope with more than `N` vertices, exactly two automorphisms `1` and `σ`, and the circle as its shape space with names.

```lean
def NamelessShapes.Remarks.HasOneSwap : ℕ → {V : Type} → [Fintype V] → (V → Fin 4 → ℝ) → Equiv.Perm V → Prop :=
fun (N : ℕ) {V : Type} [Fintype V] (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V) ↦
  N < Fintype.card V ∧
    NamelessShapes.Challenge.IsPolytope v ∧
      σ ≠ 1 ∧
        (∀ (τ : Equiv.Perm V), NamelessShapes.Challenge.IsCombIso v v τ ↔ τ = 1 ∨ τ = σ) ∧
          Nonempty (NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑NamelessShapes.Examples.circle)
```

Uses: [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Examples.circle`](#def-namelessshapes-examples-circle).

### File `NamelessShapes/BasicMaps.lean`

<a id="def-namelessshapes-remarks-positive"></a>
**`NamelessShapes.Remarks.positive`** (line 54). The set `{y > 0}` of the real line.

```lean
def NamelessShapes.Remarks.positive : Set (Fin 1 → ℝ) :=
{y : Fin 1 → ℝ | 0 < y 0}
```

<a id="def-namelessshapes-remarks-actsbypolynomials"></a>
**`NamelessShapes.Remarks.ActsByPolynomials`** (line 81). `G` acts on `S` by polynomial maps with rational coefficients.

```lean
def NamelessShapes.Remarks.ActsByPolynomials : (G : Type) →
  [inst : Group G] → {ν : Type} → (S : Set (ν → ℝ)) → [MulAction G ↑S] → Prop :=
fun (G : Type) [Group G] {ν : Type} (S : Set (ν → ℝ)) [MulAction G ↑S] ↦
  ∀ (g : G), ∃ (p : ν → MvPolynomial ν ℚ), ∀ (y : ↑S) (i : ν), ↑(g • y) i = (MvPolynomial.aeval ↑y) (p i)
```

### File `NamelessShapes/CarrierStars.lean`

<a id="def-namelessshapes-carrierstars-allforms"></a>
**`NamelessShapes.CarrierStars.AllForms`** (line 411). The names of all facet forms of `X_y` and of all cuts.

```lean
def NamelessShapes.CarrierStars.AllForms : {m n : ℕ} →
  {G V : Type} →
    [inst : Group G] →
      [inst_1 : MulAction G V] →
        {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} →
          {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ} →
            {V0 : Set V} → (D : PL.N2.CutData G X V0) → Set (PL.N2.FN D) :=
fun {m n : ℕ} {G V : Type} [Group G] [MulAction G V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)}
    {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ} {V0 : Set V} (D : PL.N2.CutData G X V0) ↦
  {p : PL.N2.FN D |
    match p with
    | Sum.inl Z => PL.N2.Fc X Z
    | Sum.inr q => ∃ (v : V) (w : V), PL.N2.Eg X V0 v w ∧ q.fst = s(v, w)}
```

Uses: [`PT4.Ari.Basic`](#def-pt4-ari-basic), [`PL.N2.CutData`](#def-pl-n2-cutdata), [`PL.N2.Fc`](#def-pl-n2-fc), [`PL.N2.Eg`](#def-pl-n2-eg), [`PL.N2.Idx`](#def-pl-n2-idx), [`PL.N2.turn`](#def-pl-n2-turn), [`PL.N2.FN`](#def-pl-n2-fn).

<a id="def-namelessshapes-carrierstars-claimsab"></a>
**`NamelessShapes.CarrierStars.ClaimsAB`** (line 434). **The claims (a) and (b) of Lemma 3.4** for the cuts `D` and the integer `ω`.

```lean
def NamelessShapes.CarrierStars.ClaimsAB : {m n : ℕ} →
  {G V : Type} →
    [inst : Group G] →
      [inst_1 : MulAction G V] →
        [Fintype V] →
          {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} →
            [MulAction G ↑(PT4.Ari.Basic E0 H0)] →
              {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ} →
                {V0 : Set V} → (G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)) → PL.N2.CutData G X V0 → ℕ → Prop :=
fun {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)}
    [MulAction G ↑(PT4.Ari.Basic E0 H0)] {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ} {V0 : Set V}
    (ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)) (D : PL.N2.CutData G X V0) (ω : ℕ) ↦
  (∃ (N : Type) (x : Fintype N) (pt : N → V) (x : ↑(PT4.Ari.Basic E0 H0) → { a : V // a ∉ V0 } ⊕ N → Fin (m + 1) → ℝ),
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
                  ∀ v ∈ V0, PT4Fin.IsFacet (x y) {j : { a : V // a ∉ V0 } ⊕ N | (PL.N2.hv D ω v y) (1, x y j) = 0}) ∧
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
                      {z : Fin (m + 1) → ℝ | z ∈ NamelessShapes.Remarks.KK ρ D ω y ∧ (PL.N2.hv D ω v y) (1, z) = 0} ∧
                    {z : Fin (m + 1) → ℝ |
                          (PL.N2.hv D ω v y) (1, z) = 0 ∧ ∀ p ∈ PL.N2.IN D v, 0 ≤ (PL.N2.fm ρ D p y) (1, z)} =
                        {z : Fin (m + 1) → ℝ | z ∈ NamelessShapes.Remarks.KK ρ D ω y ∧ (PL.N2.hv D ω v y) (1, z) = 0} ∧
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

Uses: [`PT4.Ari.Basic`](#def-pt4-ari-basic), [`PT4Fin.IsFacet`](#def-pt4fin-isfacet), [`PL.N2.fm`](#def-pl-n2-fm), [`PL.N2.CutData`](#def-pl-n2-cutdata), [`NamelessShapes.CarrierStars.AllForms`](#def-namelessshapes-carrierstars-allforms), [`NamelessShapes.Remarks.UU`](#def-namelessshapes-remarks-uu), [`PU6.IsCombIso`](#def-pu6-iscombiso), [`MarkedFacets.LargeLayouts.IsStar`](#def-markedfacets-largelayouts-isstar), [`PL.N2.IN`](#def-pl-n2-in), [`PT4Fin.Eh`](#def-pt4fin-eh), [`PL.N2.hv`](#def-pl-n2-hv), [`NamelessShapes.Remarks.KK`](#def-namelessshapes-remarks-kk), [`PL.N2.Hosts`](#def-pl-n2-hosts), [`PL.N2.FN`](#def-pl-n2-fn), [`PU6.IsPolytope`](#def-pu6-ispolytope).

### File `NamelessShapes/CircleExample.lean`

<a id="def-namelessshapes-examples-circle"></a>
**`NamelessShapes.Examples.circle`** (line 81). The unit circle `x² + z² = 1`; the point `y` has the coordinates `x = y 0` and `z = y 1`.

```lean
def NamelessShapes.Examples.circle : Set (Fin 2 → ℝ) :=
{y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 = 1}
```

<a id="def-namelessshapes-examples-upsidedown"></a>
**`NamelessShapes.Examples.upsideDown`** (line 92). `(x, z) ↦ (x, -z)`.

```lean
def NamelessShapes.Examples.upsideDown : ↑NamelessShapes.Examples.circle → ↑NamelessShapes.Examples.circle :=
fun (y : ↑NamelessShapes.Examples.circle) ↦ ⟨![↑y 0, -↑y 1], NamelessShapes.Examples.upsideDown._proof_1 y⟩
```

Uses: [`NamelessShapes.Examples.circle`](#def-namelessshapes-examples-circle).

<a id="def-namelessshapes-examples-antipode"></a>
**`NamelessShapes.Examples.antipode`** (line 95). `(x, z) ↦ (-x, -z)`.

```lean
def NamelessShapes.Examples.antipode : ↑NamelessShapes.Examples.circle → ↑NamelessShapes.Examples.circle :=
fun (y : ↑NamelessShapes.Examples.circle) ↦ ⟨![-↑y 0, -↑y 1], NamelessShapes.Examples.antipode._proof_1 y⟩
```

Uses: [`NamelessShapes.Examples.circle`](#def-namelessshapes-examples-circle).

<a id="def-namelessshapes-examples-endpoint"></a>
**`NamelessShapes.Examples.endPoint`** (line 98). The points `(1, 0)` and `(-1, 0)`.

```lean
def NamelessShapes.Examples.endPoint : ℤˣ → ↑NamelessShapes.Examples.circle :=
fun (u : ℤˣ) ↦ ⟨![↑↑u, 0], NamelessShapes.Examples.endPoint._proof_1 u⟩
```

Uses: [`NamelessShapes.Examples.circle`](#def-namelessshapes-examples-circle).

### File `NamelessShapes/ClosedSurfaces.lean`

<a id="def-namelessshapes-remarks-isclosedsurface"></a>
**`NamelessShapes.Remarks.IsClosedSurface`** (line 41). A closed surface: a compact Hausdorff space, not empty, in which each point has an open neighbourhood homeomorphic to the plane.

```lean
structure NamelessShapes.Remarks.IsClosedSurface (X : Type) [TopologicalSpace X] : Prop
number of parameters: 2
fields:
  NamelessShapes.Remarks.IsClosedSurface.nonempty : Nonempty X
  NamelessShapes.Remarks.IsClosedSurface.hausdorff : T2Space X
  NamelessShapes.Remarks.IsClosedSurface.compact : CompactSpace X
  NamelessShapes.Remarks.IsClosedSurface.plane : ∀ (x : X),
      ∃ (U : Set X), IsOpen U ∧ x ∈ U ∧ Nonempty (↑U ≃ₜ EuclideanSpace ℝ (Fin 2))
constructor:
  NamelessShapes.Remarks.IsClosedSurface.mk {X : Type} [TopologicalSpace X] (nonempty : Nonempty X)
    (hausdorff : T2Space X) (compact : CompactSpace X)
    (plane : ∀ (x : X), ∃ (U : Set X), IsOpen U ∧ x ∈ U ∧ Nonempty (↑U ≃ₜ EuclideanSpace ℝ (Fin 2))) :
    NamelessShapes.Remarks.IsClosedSurface X
```

<a id="def-namelessshapes-remarks-surfacesaretriangulable"></a>
**`NamelessShapes.Remarks.SurfacesAreTriangulable`** (line 48). The triangulation theorem for closed surfaces (Radó 1925): a closed surface is homeomorphic to `|K|` for a finite complex `K` of dimension at most `2`.

```lean
def NamelessShapes.Remarks.SurfacesAreTriangulable : Prop :=
∀ (X : Type) [inst : TopologicalSpace X],
  NamelessShapes.Remarks.IsClosedSurface X →
    ∃ (ι : Type) (x : Fintype ι) (K : Set (Finset ι)),
      NamelessShapes.Challenge.IsComplex K ∧
        (∀ F ∈ K, F.card ≤ 2 + 1) ∧ Nonempty (X ≃ₜ ↑(NamelessShapes.Challenge.space K))
```

Uses: [`NamelessShapes.Challenge.IsComplex`](VERIFY.md#def-namelessshapes-challenge-iscomplex), [`NamelessShapes.Remarks.IsClosedSurface`](#def-namelessshapes-remarks-isclosedsurface), [`NamelessShapes.Challenge.space`](VERIFY.md#def-namelessshapes-challenge-space).

### File `NamelessShapes/CrossPolytopeOrCube.lean`

<a id="def-namelessshapes-remarks-signedpermutationskeep"></a>
**`NamelessShapes.Remarks.SignedPermutationsKeep`** (line 40). The set of the vertices of `w` is kept by all signed permutations of the coordinates.

```lean
def NamelessShapes.Remarks.SignedPermutationsKeep : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Prop :=
fun {V : Type} {d : ℕ} (w : V → Fin d → ℝ) ↦
  ∀ (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (a : V), ∃ (b : V), w b = fun (i : Fin d) ↦ ↑↑(ε i) * w a (σ i)
```

### File `NamelessShapes/CubeAndCrossPolytope.lean`

<a id="def-namelessshapes-remarks-mirrormap"></a>
**`NamelessShapes.Remarks.mirrorMap`** (line 40). The reflection in the coordinate hyperplane `x_i = 0`.

```lean
def NamelessShapes.Remarks.mirrorMap : {d : ℕ} → Fin d → (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ :=
fun {d : ℕ} (i : Fin d) ↦ LinearMap.id - 2 • (LinearMap.proj i).smulRight (Pi.single i 1)
```

### File `NamelessShapes/CutVectors.lean`

<a id="def-namelessshapes-cutvectors-cutpolyhedron"></a>
**`NamelessShapes.CutVectors.cutPolyhedron`** (line 35). The polyhedron `{z ≥ 0, ⟨a^r, z⟩ ≥ 1 for all r}`.

```lean
def NamelessShapes.CutVectors.cutPolyhedron : {D : ℕ} → {ι : Type} → (ι → Fin D → ℝ) → Set (Fin D → ℝ) :=
fun {D : ℕ} {ι : Type} (a : ι → Fin D → ℝ) ↦
  {z : Fin D → ℝ | (∀ (s : Fin D), 0 ≤ z s) ∧ ∀ (r : ι), 1 ≤ ∑ s : Fin D, a r s * z s}
```

<a id="def-namelessshapes-cutvectors-tight"></a>
**`NamelessShapes.CutVectors.Tight`** (line 38). The inequality with the name `c` is an equality at `z`: `z_s = 0`, or `⟨a^r, z⟩ = 1`.

```lean
def NamelessShapes.CutVectors.Tight : {D : ℕ} → {ι : Type} → (ι → Fin D → ℝ) → (Fin D → ℝ) → Fin D ⊕ ι → Prop :=
fun {D : ℕ} {ι : Type} (a : ι → Fin D → ℝ) (z : Fin D → ℝ) ↦
  Sum.elim (fun (s : Fin D) ↦ z s = 0) fun (r : ι) ↦ ∑ s : Fin D, a r s * z s = 1
```

<a id="def-namelessshapes-cutvectors-linearpart"></a>
**`NamelessShapes.CutVectors.linearPart`** (line 41). The linear part of the inequality with the name `c`.

```lean
def NamelessShapes.CutVectors.linearPart : {D : ℕ} → {ι : Type} → (ι → Fin D → ℝ) → Fin D ⊕ ι → Fin D → ℝ :=
fun {D : ℕ} {ι : Type} (a : ι → Fin D → ℝ) ↦ Sum.elim (fun (s : Fin D) ↦ Pi.single s 1) a
```

<a id="def-namelessshapes-cutvectors-issimplelist"></a>
**`NamelessShapes.CutVectors.IsSimpleList`** (line 44). The polyhedron is simple.

```lean
def NamelessShapes.CutVectors.IsSimpleList : {D : ℕ} → {ι : Type} → (ι → Fin D → ℝ) → Prop :=
fun {D : ℕ} {ι : Type} (a : ι → Fin D → ℝ) ↦
  ∀ z ∈ NamelessShapes.CutVectors.cutPolyhedron a,
    LinearIndepOn ℝ (NamelessShapes.CutVectors.linearPart a) {c : Fin D ⊕ ι | NamelessShapes.CutVectors.Tight a z c}
```

Uses: [`NamelessShapes.CutVectors.linearPart`](#def-namelessshapes-cutvectors-linearpart), [`NamelessShapes.CutVectors.Tight`](#def-namelessshapes-cutvectors-tight), [`NamelessShapes.CutVectors.cutPolyhedron`](#def-namelessshapes-cutvectors-cutpolyhedron).

<a id="def-namelessshapes-cutvectors-allfacets"></a>
**`NamelessShapes.CutVectors.AllFacets`** (line 47). Each of the `D + R` inequalities gives a facet.

```lean
def NamelessShapes.CutVectors.AllFacets : {D : ℕ} → {ι : Type} → (ι → Fin D → ℝ) → Prop :=
fun {D : ℕ} {ι : Type} (a : ι → Fin D → ℝ) ↦
  ∀ (c : Fin D ⊕ ι),
    ∃ z ∈ NamelessShapes.CutVectors.cutPolyhedron a,
      NamelessShapes.CutVectors.Tight a z c ∧ ∀ (c' : Fin D ⊕ ι), c' ≠ c → ¬NamelessShapes.CutVectors.Tight a z c'
```

Uses: [`NamelessShapes.CutVectors.Tight`](#def-namelessshapes-cutvectors-tight), [`NamelessShapes.CutVectors.cutPolyhedron`](#def-namelessshapes-cutvectors-cutpolyhedron).

### File `NamelessShapes/DefinitionTies.lean`

<a id="def-namelessshapes-definitionties-line"></a>
**`NamelessShapes.DefinitionTies.line`** (line 81). The real line, as a set of points with one coordinate.

```lean
@[reducible] def NamelessShapes.DefinitionTies.line : Set (Fin 1 → ℝ) :=
Set.univ
```

<a id="def-namelessshapes-definitionties-absmap"></a>
**`NamelessShapes.DefinitionTies.absMap`** (line 84). The absolute value on the line.

```lean
def NamelessShapes.DefinitionTies.absMap : ↑NamelessShapes.DefinitionTies.line → Fin 1 → ℝ :=
fun (y : ↑NamelessShapes.DefinitionTies.line) (x : Fin 1) ↦ |↑y 0|
```

Uses: [`NamelessShapes.DefinitionTies.line`](#def-namelessshapes-definitionties-line).

### File `NamelessShapes/ExampleInterval.lean`

<a id="def-namelessshapes-examples-arc"></a>
**`NamelessShapes.Examples.arc`** (line 45). The parabola arc `z² = x`, `x < 1`; the point `y` has the coordinates `x = y 0` and `z = y 1`.

```lean
def NamelessShapes.Examples.arc : Set (Fin 2 → ℝ) :=
{y : Fin 2 → ℝ | y 1 ^ 2 = y 0 ∧ y 0 < 1}
```

<a id="def-namelessshapes-examples-flip"></a>
**`NamelessShapes.Examples.flip`** (line 48). The map `(x, z) ↦ (x, -z)` of the arc.

```lean
def NamelessShapes.Examples.flip : ↑NamelessShapes.Examples.arc → ↑NamelessShapes.Examples.arc :=
fun (y : ↑NamelessShapes.Examples.arc) ↦ ⟨![↑y 0, -↑y 1], NamelessShapes.Examples.flip._proof_1 y⟩
```

Uses: [`NamelessShapes.Examples.arc`](#def-namelessshapes-examples-arc).

<a id="def-namelessshapes-examples-vertexpoint"></a>
**`NamelessShapes.Examples.vertexPoint`** (line 61). The point `(0, 0)` of the arc.

```lean
def NamelessShapes.Examples.vertexPoint : ↑NamelessShapes.Examples.arc :=
⟨![0, 0], NamelessShapes.Examples.vertexPoint._proof_1⟩
```

Uses: [`NamelessShapes.Examples.arc`](#def-namelessshapes-examples-arc).

<a id="def-namelessshapes-examples-isintervalpolytope"></a>
**`NamelessShapes.Examples.IsIntervalPolytope`** (line 193). The clauses of Example 7.1 about one `4`-polytope `v`: `σ` is its second automorphism, `Θ` and `Θ₀` are the homeomorphisms from its two shape spaces to the arc and to `[0,1)`, and `W y` is the chosen realization in the class `Θ⁻¹(y)`.

```lean
structure NamelessShapes.Examples.IsIntervalPolytope {V : Type} (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V)
  (Θ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑NamelessShapes.Examples.arc)
  (Θ₀ : NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ ↑(Set.Ico 0 1))
  (W : ↑NamelessShapes.Examples.arc → NamelessShapes.Challenge.Realization v) : Prop
number of parameters: 6
fields:
  NamelessShapes.Examples.IsIntervalPolytope.ne_one : σ ≠ 1
  NamelessShapes.Examples.IsIntervalPolytope.automorphisms : ∀ (τ : Equiv.Perm V),
      NamelessShapes.Challenge.IsCombIso v v τ ↔ τ = 1 ∨ τ = σ
  NamelessShapes.Examples.IsIntervalPolytope.continuous : Continuous W
  NamelessShapes.Examples.IsIntervalPolytope.inClass : ∀ (y : ↑NamelessShapes.Examples.arc),
      Θ (NamelessShapes.Challenge.cls (W y)) = y
  NamelessShapes.Examples.IsIntervalPolytope.action : ∀ (w w' : NamelessShapes.Challenge.Realization v),
      NamelessShapes.Challenge.IsRenamed σ w w' →
        Θ (NamelessShapes.Challenge.cls w') = NamelessShapes.Examples.flip (Θ (NamelessShapes.Challenge.cls w))
  NamelessShapes.Examples.IsIntervalPolytope.forget : ∀ (w : NamelessShapes.Challenge.Realization v),
      ↑(Θ₀ (NamelessShapes.Challenge.cls₀ w)) = ↑(Θ (NamelessShapes.Challenge.cls w)) 0
  NamelessShapes.Examples.IsIntervalPolytope.matrix : ∀ (y : ↑NamelessShapes.Examples.arc) (a : V) (k : Fin 4),
      ![-1, -1, 1, 1] k * ↑(W y) a k = ↑(W (NamelessShapes.Examples.flip y)) (σ a) k
  NamelessShapes.Examples.IsIntervalPolytope.two_classes : ∀ (y : ↑NamelessShapes.Examples.arc),
      ↑y 1 ≠ 0 →
        NamelessShapes.Challenge.cls (W y) ≠ NamelessShapes.Challenge.cls (W (NamelessShapes.Examples.flip y)) ∧
          NamelessShapes.Challenge.cls₀ (W y) = NamelessShapes.Challenge.cls₀ (W (NamelessShapes.Examples.flip y)) ∧
            ∀ (w : NamelessShapes.Challenge.Realization v),
              NamelessShapes.Challenge.cls₀ w = NamelessShapes.Challenge.cls₀ (W y) ↔
                NamelessShapes.Challenge.cls w = NamelessShapes.Challenge.cls (W y) ∨
                  NamelessShapes.Challenge.cls w = NamelessShapes.Challenge.cls (W (NamelessShapes.Examples.flip y))
  NamelessShapes.Examples.IsIntervalPolytope.symmetric : ∀ (a : V) (k : Fin 4),
      ![-1, -1, 1, 1] k * ↑(W NamelessShapes.Examples.vertexPoint) a k =
        ↑(W NamelessShapes.Examples.vertexPoint) (σ a) k
  NamelessShapes.Examples.IsIntervalPolytope.endPoint : ↑(Θ₀
          (NamelessShapes.Challenge.cls₀ (W NamelessShapes.Examples.vertexPoint))) =
      0
constructor:
  NamelessShapes.Examples.IsIntervalPolytope.mk {V : Type} {v : V → Fin 4 → ℝ} {σ : Equiv.Perm V}
    {Θ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑NamelessShapes.Examples.arc}
    {Θ₀ : NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ ↑(Set.Ico 0 1)}
    {W : ↑NamelessShapes.Examples.arc → NamelessShapes.Challenge.Realization v} (ne_one : σ ≠ 1)
    (automorphisms : ∀ (τ : Equiv.Perm V), NamelessShapes.Challenge.IsCombIso v v τ ↔ τ = 1 ∨ τ = σ)
    (continuous : Continuous W)
    (inClass : ∀ (y : ↑NamelessShapes.Examples.arc), Θ (NamelessShapes.Challenge.cls (W y)) = y)
    (action :
      ∀ (w w' : NamelessShapes.Challenge.Realization v),
        NamelessShapes.Challenge.IsRenamed σ w w' →
          Θ (NamelessShapes.Challenge.cls w') = NamelessShapes.Examples.flip (Θ (NamelessShapes.Challenge.cls w)))
    (forget :
      ∀ (w : NamelessShapes.Challenge.Realization v),
        ↑(Θ₀ (NamelessShapes.Challenge.cls₀ w)) = ↑(Θ (NamelessShapes.Challenge.cls w)) 0)
    (matrix :
      ∀ (y : ↑NamelessShapes.Examples.arc) (a : V) (k : Fin 4),
        ![-1, -1, 1, 1] k * ↑(W y) a k = ↑(W (NamelessShapes.Examples.flip y)) (σ a) k)
    (two_classes :
      ∀ (y : ↑NamelessShapes.Examples.arc),
        ↑y 1 ≠ 0 →
          NamelessShapes.Challenge.cls (W y) ≠ NamelessShapes.Challenge.cls (W (NamelessShapes.Examples.flip y)) ∧
            NamelessShapes.Challenge.cls₀ (W y) = NamelessShapes.Challenge.cls₀ (W (NamelessShapes.Examples.flip y)) ∧
              ∀ (w : NamelessShapes.Challenge.Realization v),
                NamelessShapes.Challenge.cls₀ w = NamelessShapes.Challenge.cls₀ (W y) ↔
                  NamelessShapes.Challenge.cls w = NamelessShapes.Challenge.cls (W y) ∨
                    NamelessShapes.Challenge.cls w = NamelessShapes.Challenge.cls (W (NamelessShapes.Examples.flip y)))
    (symmetric :
      ∀ (a : V) (k : Fin 4),
        ![-1, -1, 1, 1] k * ↑(W NamelessShapes.Examples.vertexPoint) a k =
          ↑(W NamelessShapes.Examples.vertexPoint) (σ a) k)
    (endPoint : ↑(Θ₀ (NamelessShapes.Challenge.cls₀ (W NamelessShapes.Examples.vertexPoint))) = 0) :
    NamelessShapes.Examples.IsIntervalPolytope v σ Θ Θ₀ W
```

Uses: [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Examples.arc`](#def-namelessshapes-examples-arc), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Examples.flip`](#def-namelessshapes-examples-flip), [`NamelessShapes.Challenge.IsRenamed`](VERIFY.md#def-namelessshapes-challenge-isrenamed), [`NamelessShapes.Examples.vertexPoint`](#def-namelessshapes-examples-vertexpoint), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.cls₀`](VERIFY.md#def-namelessshapes-challenge-cls-sub0), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls), [`NamelessShapes.Challenge.ShapeSpace₀`](VERIFY.md#def-namelessshapes-challenge-shapespace-sub0).

<a id="def-namelessshapes-examples-example-7-1"></a>
**`NamelessShapes.Examples.Example_7_1`** (line 216). **Example 7.1**, as a proposition.

```lean
def NamelessShapes.Examples.Example_7_1 : Prop :=
(∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ),
    NamelessShapes.Challenge.IsPolytope v →
      IsEmpty (NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑(Set.Icc 0 1)) ∧
        IsEmpty (NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑(Set.Ico 0 1))) ∧
  (∀ (N : ℕ),
      ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ),
        N < Fintype.card V ∧
          NamelessShapes.Challenge.IsPolytope v ∧ Nonempty (NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ ↑(Set.Icc 0 1))) ∧
    NamelessShapes.Challenge.IsBasic NamelessShapes.Examples.arc ∧
      Nonempty (↑NamelessShapes.Examples.arc ≃ₜ ↑(Set.Ioo (-1) 1)) ∧
        {x : ℝ | 0 ≤ x ∧ x < 1} = Set.Ico 0 1 ∧
          ∀ (N : ℕ),
            ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V) (Θ :
              NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑NamelessShapes.Examples.arc) (Θ₀ :
              NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ ↑(Set.Ico 0 1)) (W :
              ↑NamelessShapes.Examples.arc → NamelessShapes.Challenge.Realization v),
              N < Fintype.card V ∧
                NamelessShapes.Challenge.IsPolytope v ∧ NamelessShapes.Examples.IsIntervalPolytope v σ Θ Θ₀ W
```

Uses: [`NamelessShapes.Examples.IsIntervalPolytope`](#def-namelessshapes-examples-isintervalpolytope), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Examples.arc`](#def-namelessshapes-examples-arc), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsBasic`](VERIFY.md#def-namelessshapes-challenge-isbasic), [`NamelessShapes.Challenge.ShapeSpace₀`](VERIFY.md#def-namelessshapes-challenge-shapespace-sub0).

### File `NamelessShapes/ExampleNotLocallyCompact.lean`

<a id="def-namelessshapes-examples-trianglewithcorner"></a>
**`NamelessShapes.Examples.triangleWithCorner`** (line 43). The open triangle with the corners `a`, `b`, `c`, together with the corner `a`.

```lean
def NamelessShapes.Examples.triangleWithCorner : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → Set (Fin 2 → ℝ) :=
fun (a b c : Fin 2 → ℝ) ↦
  {x : Fin 2 → ℝ | x = a ∨ ∃ (r : ℝ) (s : ℝ) (t : ℝ), 0 < r ∧ 0 < s ∧ 0 < t ∧ r + s + t = 1 ∧ x = r • a + s • b + t • c}
```

<a id="def-namelessshapes-examples-corner"></a>
**`NamelessShapes.Examples.corner`** (line 101). The corner.

```lean
def NamelessShapes.Examples.corner : (a b c : Fin 2 → ℝ) → ↑(NamelessShapes.Examples.triangleWithCorner a b c) :=
fun (a b c : Fin 2 → ℝ) ↦ ⟨a, NamelessShapes.Examples.corner._proof_1 a b c⟩
```

Uses: [`NamelessShapes.Examples.triangleWithCorner`](#def-namelessshapes-examples-trianglewithcorner).

<a id="def-namelessshapes-examples-example-6-2"></a>
**`NamelessShapes.Examples.Example_6_2`** (line 215). **Example 6.2**, as a proposition.

```lean
def NamelessShapes.Examples.Example_6_2 : Prop :=
(∀ (a b c : Fin 2 → ℝ),
    AffineIndependent ℝ ![a, b, c] →
      NamelessShapes.Challenge.IsRealSemialgebraic (NamelessShapes.Examples.triangleWithCorner a b c) ∧
        (∀ N ∈ nhds (NamelessShapes.Examples.corner a b c), ¬IsCompact N) ∧
          ¬LocallyCompactSpace ↑(NamelessShapes.Examples.triangleWithCorner a b c) ∧
            ∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ),
              NamelessShapes.Challenge.IsPolytope v →
                IsEmpty
                    (NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ ↑(NamelessShapes.Examples.triangleWithCorner a b c)) ∧
                  IsEmpty
                    (NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑(NamelessShapes.Examples.triangleWithCorner a b c))) ∧
  (∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)), NamelessShapes.Challenge.IsBasic S → LocallyCompactSpace ↑S) ∧
    NamelessShapes.Challenge.IsSemialgebraic (NamelessShapes.Examples.triangleWithCorner ![0, 0] ![1, 0] ![0, 1]) ∧
      AffineIndependent ℝ ![![0, 0], ![1, 0], ![0, 1]]
```

Uses: [`NamelessShapes.Challenge.IsSemialgebraic`](VERIFY.md#def-namelessshapes-challenge-issemialgebraic), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsRealSemialgebraic`](#def-namelessshapes-challenge-isrealsemialgebraic), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Examples.triangleWithCorner`](#def-namelessshapes-examples-trianglewithcorner), [`NamelessShapes.Challenge.IsBasic`](VERIFY.md#def-namelessshapes-challenge-isbasic), [`NamelessShapes.Examples.corner`](#def-namelessshapes-examples-corner), [`NamelessShapes.Challenge.ShapeSpace₀`](VERIFY.md#def-namelessshapes-challenge-shapespace-sub0).

### File `NamelessShapes/Fields/HyperplaneElements.lean`

<a id="def-namelessshapes-fields-fixeshyperplane"></a>
**`NamelessShapes.Fields.FixesHyperplane`** (line 33). A linear bijection A of R^d, not the identity, that fixes each point of a hyperplane through 0: the hyperplane is the set of the zeros of the linear form with the coefficients a, a ≠ 0.

```lean
def NamelessShapes.Fields.FixesHyperplane : {d : ℕ} → ((Fin d → ℝ) ≃ₗ[ℝ] Fin d → ℝ) → Prop :=
fun {d : ℕ} (A : (Fin d → ℝ) ≃ₗ[ℝ] Fin d → ℝ) ↦
  A ≠ 1 ∧ ∃ (a : Fin d → ℝ), a ≠ 0 ∧ ∀ (x : Fin d → ℝ), ∑ k : Fin d, a k * x k = 0 → A x = x
```

### File `NamelessShapes/Fields/TheoremF.lean`

<a id="def-namelessshapes-fields-isregularofrealization"></a>
**`NamelessShapes.Fields.IsRegularOfRealization`** (line 44). `f w` is a regular function of the realization `w` of `v`: one quotient of two polynomials with rational coefficients in the coordinates of `w` whose denominator has no zero on the realizations.

```lean
def NamelessShapes.Fields.IsRegularOfRealization : {V : Type} →
  {d : ℕ} → (v : V → Fin d → ℝ) → (NamelessShapes.Challenge.Realization v → ℝ) → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (f : NamelessShapes.Challenge.Realization v → ℝ) ↦
  ∃ (p : MvPolynomial (V × Fin d) ℚ) (q : MvPolynomial (V × Fin d) ℚ),
    ∀ (w : NamelessShapes.Challenge.Realization v),
      (MvPolynomial.aeval fun (a : V × Fin d) ↦ ↑w a.1 a.2) q ≠ 0 ∧
        f w =
          (MvPolynomial.aeval fun (a : V × Fin d) ↦ ↑w a.1 a.2) p /
            (MvPolynomial.aeval fun (a : V × Fin d) ↦ ↑w a.1 a.2) q
```

Uses: [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope).

### File `NamelessShapes/FigureOne.lean`

<a id="def-namelessshapes-figure-pt"></a>
**`NamelessShapes.Figure.pt`** (line 56). The point `t` of the leg `k` of the star with `m` legs.

```lean
def NamelessShapes.Figure.pt : {m : ℕ} → Fin m → ↑(Set.Ico 0 1) → NamelessShapes.Challenge.Star m :=
fun {m : ℕ} (k : Fin m) (t : ↑(Set.Ico 0 1)) ↦
  Quot.mk (fun (p q : Fin m × ↑(Set.Ico 0 1)) ↦ p = q ∨ ↑p.2 = 0 ∧ ↑q.2 = 0) (k, t)
```

Uses: [`NamelessShapes.Challenge.Star`](VERIFY.md#def-namelessshapes-challenge-star).

<a id="def-namelessshapes-figure-o"></a>
**`NamelessShapes.Figure.o`** (line 59). The number `0` of `[0,1)`.

```lean
def NamelessShapes.Figure.o : ↑(Set.Ico 0 1) :=
⟨0, NamelessShapes.Figure.o._proof_1⟩
```

<a id="def-namelessshapes-figure-centre"></a>
**`NamelessShapes.Figure.centre`** (line 62). The centre of the star with six legs.

```lean
def NamelessShapes.Figure.centre : NamelessShapes.Challenge.Star 6 :=
NamelessShapes.Figure.pt 0 NamelessShapes.Figure.o
```

Uses: [`NamelessShapes.Figure.pt`](#def-namelessshapes-figure-pt), [`NamelessShapes.Figure.o`](#def-namelessshapes-figure-o), [`NamelessShapes.Challenge.Star`](VERIFY.md#def-namelessshapes-challenge-star).

<a id="def-namelessshapes-figure-legs"></a>
**`NamelessShapes.Figure.legs`** (line 67). A map of the legs gives a map of the stars.

```lean
def NamelessShapes.Figure.legs : {m n : ℕ} →
  (Fin m → Fin n) → NamelessShapes.Challenge.Star m → NamelessShapes.Challenge.Star n :=
fun {m n : ℕ} (f : Fin m → Fin n) ↦
  Quot.map (fun (p : Fin m × ↑(Set.Ico 0 1)) ↦ (f p.1, p.2)) (NamelessShapes.Figure.legs._proof_1 f)
```

Uses: [`NamelessShapes.Challenge.Star`](VERIFY.md#def-namelessshapes-challenge-star).

<a id="def-namelessshapes-figure-opposite"></a>
**`NamelessShapes.Figure.opposite`** (line 73). The map of the star with six legs that exchanges opposite legs: the leg `k` goes to the leg `k + 3` (mod `6`).

```lean
def NamelessShapes.Figure.opposite : NamelessShapes.Challenge.Star 6 → NamelessShapes.Challenge.Star 6 :=
NamelessShapes.Figure.legs fun (k : Fin 6) ↦ k + 3
```

Uses: [`NamelessShapes.Figure.legs`](#def-namelessshapes-figure-legs), [`NamelessShapes.Challenge.Star`](VERIFY.md#def-namelessshapes-challenge-star).

<a id="def-namelessshapes-figure-fold"></a>
**`NamelessShapes.Figure.fold`** (line 76). The map from the star with six legs to the star with three legs that takes the leg `k` to the leg `k` (mod `3`).

```lean
def NamelessShapes.Figure.fold : NamelessShapes.Challenge.Star 6 → NamelessShapes.Challenge.Star 3 :=
NamelessShapes.Figure.legs ![0, 1, 2, 0, 1, 2]
```

Uses: [`NamelessShapes.Figure.legs`](#def-namelessshapes-figure-legs), [`NamelessShapes.Challenge.Star`](VERIFY.md#def-namelessshapes-challenge-star).

<a id="def-namelessshapes-figure-drawing"></a>
**`NamelessShapes.Figure.drawing`** (line 130). The drawing on the left of the figure: the point `t` of the leg `k` is at the distance `t` from the centre, at the angle `30° + 60° k`.

```lean
def NamelessShapes.Figure.drawing : NamelessShapes.Challenge.Star 6 → ℂ :=
Quot.lift (fun (p : Fin 6 × ↑(Set.Ico 0 1)) ↦ ↑↑p.2 * Complex.exp (↑(Real.pi / 6 + ↑↑p.1 * (Real.pi / 3)) * Complex.I))
  NamelessShapes.Figure.drawing._proof_3
```

Uses: [`NamelessShapes.Challenge.Star`](VERIFY.md#def-namelessshapes-challenge-star).

<a id="def-namelessshapes-figure-graph"></a>
**`NamelessShapes.Figure.graph`** (line 152). The graph with the centre `0`, the other vertices `1`, `2`, `3` and the edges `{0,1}`, `{0,2}`, `{0,3}`.

```lean
def NamelessShapes.Figure.graph : Set (Finset (Fin 4)) :=
{F : Finset (Fin 4) | F.Nonempty ∧ ∃ (i : Fin 4), F ⊆ {0, i}}
```

<a id="def-namelessshapes-figure-ends"></a>
**`NamelessShapes.Figure.ends`** (line 155). The vertices `1`, `2`, `3`.

```lean
def NamelessShapes.Figure.ends : Set (Finset (Fin 4)) :=
{F : Finset (Fin 4) | ∃ (i : Fin 4), i ≠ 0 ∧ F = {i}}
```

<a id="def-namelessshapes-figure-instdecidablepredfinsetfinofnatnatmemsetgraph"></a>
**`NamelessShapes.Figure.instDecidablePredFinsetFinOfNatNatMemSetGraph`** (line 158). It is decidable whether a set of names is in `graph`.

```lean
@[instance_reducible] def NamelessShapes.Figure.instDecidablePredFinsetFinOfNatNatMemSetGraph : DecidablePred
  fun (x : Finset (Fin 4)) ↦ x ∈ NamelessShapes.Figure.graph :=
fun (F : Finset (Fin 4)) ↦
  { decide := decide F.Nonempty && decide (∃ (i : Fin 4), F ⊆ {0, i}),
    reflects_decide := NamelessShapes.Figure.instDecidablePredFinsetFinOfNatNatMemSetGraph._proof_1 F }
```

Uses: [`NamelessShapes.Figure.graph`](#def-namelessshapes-figure-graph).

<a id="def-namelessshapes-figure-instdecidablepredfinsetfinofnatnatmemsetends"></a>
**`NamelessShapes.Figure.instDecidablePredFinsetFinOfNatNatMemSetEnds`** (line 159). It is decidable whether a set of names is in `ends`.

```lean
@[instance_reducible] def NamelessShapes.Figure.instDecidablePredFinsetFinOfNatNatMemSetEnds : DecidablePred
  fun (x : Finset (Fin 4)) ↦ x ∈ NamelessShapes.Figure.ends :=
fun (F : Finset (Fin 4)) ↦
  { decide := decide (∃ k < 4, ∀ (h : k < 4), (fun (i : Fin 4) ↦ i ≠ 0 ∧ F = {i}) ⟨k, h⟩),
    reflects_decide := NamelessShapes.Figure.instDecidablePredFinsetFinOfNatNatMemSetEnds._proof_1 F }
```

Uses: [`NamelessShapes.Figure.ends`](#def-namelessshapes-figure-ends).

<a id="def-namelessshapes-figure-sub2"></a>
**`NamelessShapes.Figure.σ₂`** (line 175). The second elementary symmetric function.

```lean
def NamelessShapes.Figure.σ₂ : (Fin 4 → ℝ) → ℝ :=
fun (x : Fin 4 → ℝ) ↦ ∑ F ∈ Finset.powersetCard 2 Finset.univ, ∏ i ∈ F, x i
```

<a id="def-namelessshapes-figure-cover"></a>
**`NamelessShapes.Figure.cover`** (line 178). The basic set in the proof of Theorem A for `|graph| - |ends|`: the `(x, z)` with `σ₁(x) = 1`, `x_F = 0` for the non-empty `F` outside the graph, `∑ x_F² > 0` for the `F` in the graph and not in `ends`, and `z² = σ₂(x)`.

```lean
def NamelessShapes.Figure.cover : Set (Fin 4 ⊕ Unit → ℝ) :=
{y : Fin 4 ⊕ Unit → ℝ |
  ∑ i : Fin 4, y (Sum.inl i) = 1 ∧
    (∀ (F : Finset (Fin 4)), F.Nonempty → F ∉ NamelessShapes.Figure.graph → ∏ i ∈ F, y (Sum.inl i) = 0) ∧
      0 <
          ∑ F : Finset (Fin 4) with F ∈ NamelessShapes.Figure.graph ∧ F ∉ NamelessShapes.Figure.ends,
            (∏ i ∈ F, y (Sum.inl i)) ^ 2 ∧
        y (Sum.inr ()) ^ 2 = NamelessShapes.Figure.σ₂ fun (i : Fin 4) ↦ y (Sum.inl i)}
```

Uses: [`NamelessShapes.Figure.σ₂`](#def-namelessshapes-figure-sub2), [`NamelessShapes.Figure.instDecidablePredFinsetFinOfNatNatMemSetEnds`](#def-namelessshapes-figure-instdecidablepredfinsetfinofnatnatmemsetends), [`NamelessShapes.Figure.graph`](#def-namelessshapes-figure-graph), [`NamelessShapes.Figure.instDecidablePredFinsetFinOfNatNatMemSetGraph`](#def-namelessshapes-figure-instdecidablepredfinsetfinofnatnatmemsetgraph), [`NamelessShapes.Figure.ends`](#def-namelessshapes-figure-ends).

<a id="def-namelessshapes-figure-tripod"></a>
**`NamelessShapes.Figure.Tripod`** (line 277). The star with three legs, as `|graph| - |ends|`.

```lean
@[reducible] def NamelessShapes.Figure.Tripod : Type :=
↑(NamelessShapes.Challenge.space NamelessShapes.Figure.graph \
    NamelessShapes.Challenge.space NamelessShapes.Figure.ends)
```

Uses: [`NamelessShapes.Challenge.space`](VERIFY.md#def-namelessshapes-challenge-space), [`NamelessShapes.Figure.graph`](#def-namelessshapes-figure-graph), [`NamelessShapes.Figure.ends`](#def-namelessshapes-figure-ends).

<a id="def-namelessshapes-figure-proj"></a>
**`NamelessShapes.Figure.proj`** (line 280). The projection `(x, z) ↦ x`.

```lean
def NamelessShapes.Figure.proj : ↑NamelessShapes.Figure.cover → NamelessShapes.Figure.Tripod :=
fun (y : ↑NamelessShapes.Figure.cover) ↦ ⟨fun (i : Fin 4) ↦ ↑y (Sum.inl i), NamelessShapes.Figure.proj._proof_1 y⟩
```

Uses: [`NamelessShapes.Challenge.space`](VERIFY.md#def-namelessshapes-challenge-space), [`NamelessShapes.Figure.cover`](#def-namelessshapes-figure-cover), [`NamelessShapes.Figure.graph`](#def-namelessshapes-figure-graph), [`NamelessShapes.Figure.ends`](#def-namelessshapes-figure-ends), [`NamelessShapes.Figure.Tripod`](#def-namelessshapes-figure-tripod).

<a id="def-namelessshapes-figure-edge"></a>
**`NamelessShapes.Figure.edge`** (line 289). The point of the graph with the parameter `t` on the edge `{0, c}`.

```lean
def NamelessShapes.Figure.edge : Fin 4 → ℝ → Fin 4 → ℝ :=
fun (c : Fin 4) (t : ℝ) (j : Fin 4) ↦ if j = 0 then 1 - t else if j = c then t else 0
```

<a id="def-namelessshapes-figure-c6"></a>
**`NamelessShapes.Figure.c6`** (line 299). The end of the image of the leg `k` of `T₆`.

```lean
def NamelessShapes.Figure.c6 : Fin 6 → Fin 4 :=
![1, 2, 3, 1, 2, 3]
```

<a id="def-namelessshapes-figure-e6"></a>
**`NamelessShapes.Figure.e6`** (line 301). The sign of `z` on the leg `k` of `T₆`.

```lean
def NamelessShapes.Figure.e6 : Fin 6 → ℤ :=
![1, 1, 1, -1, -1, -1]
```

<a id="def-namelessshapes-figure-leg"></a>
**`NamelessShapes.Figure.leg`** (line 376). The point `t` of the leg `k` of the basic set.

```lean
def NamelessShapes.Figure.leg : Fin 6 → ↑(Set.Ico 0 1) → ↑NamelessShapes.Figure.cover :=
fun (k : Fin 6) (t : ↑(Set.Ico 0 1)) ↦
  ⟨Sum.elim (NamelessShapes.Figure.edge (NamelessShapes.Figure.c6 k) ↑t) fun (x : Unit) ↦
      ↑(NamelessShapes.Figure.e6 k) * √((1 - ↑t) * ↑t),
    NamelessShapes.Figure.leg._proof_1 k t⟩
```

Uses: [`NamelessShapes.Figure.e6`](#def-namelessshapes-figure-e6), [`NamelessShapes.Figure.c6`](#def-namelessshapes-figure-c6), [`NamelessShapes.Figure.cover`](#def-namelessshapes-figure-cover), [`NamelessShapes.Figure.edge`](#def-namelessshapes-figure-edge).

<a id="def-namelessshapes-figure-turn"></a>
**`NamelessShapes.Figure.turn`** (line 439). The sign change `(x, z) ↦ (x, -z)`.

```lean
def NamelessShapes.Figure.turn : ↑NamelessShapes.Figure.cover → ↑NamelessShapes.Figure.cover :=
fun (y : ↑NamelessShapes.Figure.cover) ↦
  ⟨Sum.elim (fun (i : Fin 4) ↦ ↑y (Sum.inl i)) fun (x : Unit) ↦ -↑y (Sum.inr ()), NamelessShapes.Figure.turn._proof_1 y⟩
```

Uses: [`NamelessShapes.Figure.cover`](#def-namelessshapes-figure-cover).

<a id="def-namelessshapes-figure-signs"></a>
**`NamelessShapes.Figure.signs`** (line 448). The group `{1, -1}` acts on the basic set by the sign of `z`.

```lean
@[instance_reducible] def NamelessShapes.Figure.signs : MulAction ℤˣ ↑NamelessShapes.Figure.cover :=
{ smul := fun (g : ℤˣ) (y : ↑NamelessShapes.Figure.cover) ↦ if g = 1 then y else NamelessShapes.Figure.turn y,
  mul_smul := NamelessShapes.Figure.signs._proof_1, one_smul := NamelessShapes.Figure.signs._proof_2 }
```

Uses: [`NamelessShapes.Figure.cover`](#def-namelessshapes-figure-cover), [`NamelessShapes.Figure.turn`](#def-namelessshapes-figure-turn).

<a id="def-namelessshapes-figure-isproofpolytope"></a>
**`NamelessShapes.Figure.IsProofPolytope`** (line 503). What the proof of Theorem A gives for the star with three legs, `|graph| - |ends|`, in dimension `4`: a `4`-polytope `v`, an isomorphism `s` from `{1, -1}` to the group of its automorphisms, and a homeomorphism `Θ` from its shape space with names to the basic set `cover`, such that the automorphism `s(-1)` acts by `(x, z) ↦ (x, -z)`.

```lean
structure NamelessShapes.Figure.IsProofPolytope {V : Type} (v : V → Fin 4 → ℝ)
  (s : ℤˣ ≃* ↥(NamelessShapes.Challenge.Aut v))
  (Θ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑NamelessShapes.Figure.cover) : Prop
number of parameters: 4
fields:
  NamelessShapes.Figure.IsProofPolytope.polytope : NamelessShapes.Challenge.IsPolytope v
  NamelessShapes.Figure.IsProofPolytope.action : ∀ (w w' : NamelessShapes.Challenge.Realization v),
      NamelessShapes.Challenge.IsRenamed (↑(s (-1))) w w' →
        Θ (NamelessShapes.Challenge.cls w') = NamelessShapes.Figure.turn (Θ (NamelessShapes.Challenge.cls w))
constructor:
  NamelessShapes.Figure.IsProofPolytope.mk {V : Type} {v : V → Fin 4 → ℝ} {s : ℤˣ ≃* ↥(NamelessShapes.Challenge.Aut v)}
    {Θ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑NamelessShapes.Figure.cover}
    (polytope : NamelessShapes.Challenge.IsPolytope v)
    (action :
      ∀ (w w' : NamelessShapes.Challenge.Realization v),
        NamelessShapes.Challenge.IsRenamed (↑(s (-1))) w w' →
          Θ (NamelessShapes.Challenge.cls w') = NamelessShapes.Figure.turn (Θ (NamelessShapes.Challenge.cls w))) :
    NamelessShapes.Figure.IsProofPolytope v s Θ
```

Uses: [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Figure.cover`](#def-namelessshapes-figure-cover), [`NamelessShapes.Challenge.IsRenamed`](VERIFY.md#def-namelessshapes-challenge-isrenamed), [`NamelessShapes.Figure.turn`](#def-namelessshapes-figure-turn), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls).

<a id="def-namelessshapes-figure-isfigureone"></a>
**`NamelessShapes.Figure.IsFigureOne`** (line 509). The caption: `σ` is the automorphism other than the identity, `Θ₆` and `Θ₃` are the homeomorphisms from the two shape spaces to the stars.

```lean
structure NamelessShapes.Figure.IsFigureOne {V : Type} (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V)
  (Θ₆ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ NamelessShapes.Challenge.Star 6)
  (Θ₃ : NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ NamelessShapes.Challenge.Star 3) : Prop
number of parameters: 5
fields:
  NamelessShapes.Figure.IsFigureOne.ne_one : σ ≠ 1
  NamelessShapes.Figure.IsFigureOne.automorphisms : ∀ (τ : Equiv.Perm V),
      NamelessShapes.Challenge.IsCombIso v v τ ↔ τ = 1 ∨ τ = σ
  NamelessShapes.Figure.IsFigureOne.exchanges : ∀ (w w' : NamelessShapes.Challenge.Realization v),
      NamelessShapes.Challenge.IsRenamed σ w w' →
        Θ₆ (NamelessShapes.Challenge.cls w') = NamelessShapes.Figure.opposite (Θ₆ (NamelessShapes.Challenge.cls w))
  NamelessShapes.Figure.IsFigureOne.fixes : ∀ (w w' : NamelessShapes.Challenge.Realization v),
      NamelessShapes.Challenge.IsRenamed σ w w' →
        (NamelessShapes.Challenge.cls w' = NamelessShapes.Challenge.cls w ↔
          Θ₆ (NamelessShapes.Challenge.cls w) = NamelessShapes.Figure.centre)
  NamelessShapes.Figure.IsFigureOne.forget : ∀ (w : NamelessShapes.Challenge.Realization v),
      Θ₃ (NamelessShapes.Challenge.cls₀ w) = NamelessShapes.Figure.fold (Θ₆ (NamelessShapes.Challenge.cls w))
constructor:
  NamelessShapes.Figure.IsFigureOne.mk {V : Type} {v : V → Fin 4 → ℝ} {σ : Equiv.Perm V}
    {Θ₆ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ NamelessShapes.Challenge.Star 6}
    {Θ₃ : NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ NamelessShapes.Challenge.Star 3} (ne_one : σ ≠ 1)
    (automorphisms : ∀ (τ : Equiv.Perm V), NamelessShapes.Challenge.IsCombIso v v τ ↔ τ = 1 ∨ τ = σ)
    (exchanges :
      ∀ (w w' : NamelessShapes.Challenge.Realization v),
        NamelessShapes.Challenge.IsRenamed σ w w' →
          Θ₆ (NamelessShapes.Challenge.cls w') = NamelessShapes.Figure.opposite (Θ₆ (NamelessShapes.Challenge.cls w)))
    (fixes :
      ∀ (w w' : NamelessShapes.Challenge.Realization v),
        NamelessShapes.Challenge.IsRenamed σ w w' →
          (NamelessShapes.Challenge.cls w' = NamelessShapes.Challenge.cls w ↔
            Θ₆ (NamelessShapes.Challenge.cls w) = NamelessShapes.Figure.centre))
    (forget :
      ∀ (w : NamelessShapes.Challenge.Realization v),
        Θ₃ (NamelessShapes.Challenge.cls₀ w) = NamelessShapes.Figure.fold (Θ₆ (NamelessShapes.Challenge.cls w))) :
    NamelessShapes.Figure.IsFigureOne v σ Θ₆ Θ₃
```

Uses: [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Figure.opposite`](#def-namelessshapes-figure-opposite), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Figure.fold`](#def-namelessshapes-figure-fold), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsRenamed`](VERIFY.md#def-namelessshapes-challenge-isrenamed), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Figure.centre`](#def-namelessshapes-figure-centre), [`NamelessShapes.Challenge.cls₀`](VERIFY.md#def-namelessshapes-challenge-cls-sub0), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls), [`NamelessShapes.Challenge.ShapeSpace₀`](VERIFY.md#def-namelessshapes-challenge-shapespace-sub0), [`NamelessShapes.Challenge.Star`](VERIFY.md#def-namelessshapes-challenge-star).

### File `NamelessShapes/FiniteGraphs.lean`

<a id="def-namelessshapes-remarks-graphpieces"></a>
**`NamelessShapes.Remarks.GraphPieces`** (line 45). The disjoint union of the vertices of a graph and of one interval `[0,1]` for each edge.

```lean
@[reducible] def NamelessShapes.Remarks.GraphPieces : Type → Type → Type :=
fun (V E : Type) ↦ (_ : V) × Unit ⊕ (_ : E) × ↑unitInterval
```

<a id="def-namelessshapes-remarks-glue"></a>
**`NamelessShapes.Remarks.Glue`** (line 48). The gluing: the point `0` of the edge `e` is the vertex `s e`, and the point `1` is the vertex `t e`.

```lean
inductive NamelessShapes.Remarks.Glue : {V E : Type} →
  (E → V) → (E → V) → NamelessShapes.Remarks.GraphPieces V E → NamelessShapes.Remarks.GraphPieces V E → Prop
number of parameters: 4
constructors:
NamelessShapes.Remarks.Glue.start : ∀ {V E : Type} {s t : E → V} (e : E),
  NamelessShapes.Remarks.Glue s t (Sum.inr ⟨e, 0⟩) (Sum.inl ⟨s e, ()⟩)
NamelessShapes.Remarks.Glue.finish : ∀ {V E : Type} {s t : E → V} (e : E),
  NamelessShapes.Remarks.Glue s t (Sum.inr ⟨e, 1⟩) (Sum.inl ⟨t e, ()⟩)
```

Uses: [`NamelessShapes.Remarks.GraphPieces`](#def-namelessshapes-remarks-graphpieces).

<a id="def-namelessshapes-remarks-graphspace"></a>
**`NamelessShapes.Remarks.GraphSpace`** (line 53). The space of the graph with the vertices `V`, the edges `E` and the end points `s e`, `t e` of the edge `e`, with the quotient topology.

```lean
def NamelessShapes.Remarks.GraphSpace : {V E : Type} → (E → V) → (E → V) → Type :=
fun {V E : Type} (s t : E → V) ↦ Quot (NamelessShapes.Remarks.Glue s t)
```

Uses: [`NamelessShapes.Remarks.Glue`](#def-namelessshapes-remarks-glue), [`NamelessShapes.Remarks.GraphPieces`](#def-namelessshapes-remarks-graphpieces).

<a id="def-namelessshapes-remarks-insttopologicalspacegraphspace"></a>
**`NamelessShapes.Remarks.instTopologicalSpaceGraphSpace`** (line 56). The topology of the space of a graph: the quotient topology.

```lean
@[instance_reducible] def NamelessShapes.Remarks.instTopologicalSpaceGraphSpace : {V E : Type} →
  (s t : E → V) → TopologicalSpace (NamelessShapes.Remarks.GraphSpace s t) :=
fun {V E : Type} (s t : E → V) ↦
  { IsOpen := NamelessShapes.Remarks.instTopologicalSpaceGraphSpace._aux_1 s t,
    isOpen_univ := NamelessShapes.Remarks.instTopologicalSpaceGraphSpace._proof_3 s t,
    isOpen_inter := NamelessShapes.Remarks.instTopologicalSpaceGraphSpace._proof_4 s t,
    isOpen_sUnion := NamelessShapes.Remarks.instTopologicalSpaceGraphSpace._proof_5 s t }
```

Uses: [`NamelessShapes.Remarks.GraphSpace`](#def-namelessshapes-remarks-graphspace).

### File `NamelessShapes/InfinitelyManyForEachGroup.lean`

<a id="def-namelessshapes-remarks-isuniquewithgroup"></a>
**`NamelessShapes.Remarks.IsUniqueWithGroup`** (line 37). The parts of the claim for one polytope `v` and the group `G ⊂ O(d)`: it is a projectively unique `d`-polytope, its realizations form one class with names, the isometries in `G` permute its vertices, and this gives an isomorphism `s` from `G` to the group of its automorphisms; and the elements of `G` are the only affine maps that take the set of the vertices onto itself.

```lean
def NamelessShapes.Remarks.IsUniqueWithGroup : {d : ℕ} →
  Subgroup (NamelessShapes.Challenge.O d) → {V : Type} → (V → Fin d → ℝ) → Prop :=
fun {d : ℕ} (G : Subgroup (NamelessShapes.Challenge.O d)) {V : Type} (v : V → Fin d → ℝ) ↦
  NamelessShapes.Challenge.IsPolytope v ∧
    NamelessShapes.Remarks.ProjectivelyUnique v ∧
      Nat.card (NamelessShapes.Challenge.ShapeSpace v) = 1 ∧
        (∃ (s : ↥G ≃* ↥(NamelessShapes.Challenge.Aut v)),
            ∀ (g : ↥G) (a : V),
              ↑g (NamelessShapes.Challenge.point (v a)) = NamelessShapes.Challenge.point (v (↑(s g) a))) ∧
          ∀ (T : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)),
            ((⇑T '' Set.range fun (a : V) ↦ NamelessShapes.Challenge.point (v a)) =
                Set.range fun (a : V) ↦ NamelessShapes.Challenge.point (v a)) ↔
              ∃ (g : ↥G), ∀ (x : EuclideanSpace ℝ (Fin d)), T x = ↑g x
```

Uses: [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Remarks.ProjectivelyUnique`](#def-namelessshapes-remarks-projectivelyunique), [`NamelessShapes.Challenge.O`](VERIFY.md#def-namelessshapes-challenge-o), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.point`](VERIFY.md#def-namelessshapes-challenge-point).

### File `NamelessShapes/KeptCarrier.lean`

<a id="def-namelessshapes-keptexact-cu"></a>
**`NamelessShapes.KeptExact.cu`** (line 47). The number `cos(2πk/n)`: the real part of the point `exp(2πik/n)` of the circle, for `k` in `ℤ/n`.

```lean
def NamelessShapes.KeptExact.cu : {n : ℕ} → [NeZero n] → ZMod n → ℝ :=
fun {n : ℕ} [NeZero n] (k : ZMod n) ↦ (↑(ZMod.toCircle k)).re
```

<a id="def-namelessshapes-keptexact-su"></a>
**`NamelessShapes.KeptExact.su`** (line 48). The number `sin(2πk/n)`: the imaginary part of the point `exp(2πik/n)` of the circle, for `k` in `ℤ/n`.

```lean
def NamelessShapes.KeptExact.su : {n : ℕ} → [NeZero n] → ZMod n → ℝ :=
fun {n : ℕ} [NeZero n] (k : ZMod n) ↦ (↑(ZMod.toCircle k)).im
```

<a id="def-namelessshapes-keptexact-bm"></a>
**`NamelessShapes.KeptExact.BM`** (line 69). The `4 × 4` matrix with the block `(a, b; c, d)` on the first two coordinates and the block `(p, q; q, p)` on the last two.

```lean
def NamelessShapes.KeptExact.BM : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Matrix (Fin (3 + 1)) (Fin (3 + 1)) ℝ :=
fun (a b c d p q : ℝ) ↦ !![a, b, 0, 0; c, d, 0, 0; 0, 0, p, q; 0, 0, q, p]
```

<a id="def-namelessshapes-keptexact-tt"></a>
**`NamelessShapes.KeptExact.tt`** (line 92). The matrix of a pair `(σ, e)` of a symmetry of the regular `n`-gon and a sign: `t(σ)` on the first two coordinates; the last two coordinates are kept for `e = 1` and exchanged for `e = -1`.

```lean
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

Uses: [`NamelessShapes.KeptExact.su`](#def-namelessshapes-keptexact-su), [`NamelessShapes.KeptExact.cu`](#def-namelessshapes-keptexact-cu), [`NamelessShapes.KeptExact.sa`](#def-namelessshapes-keptexact-sa), [`NamelessShapes.KeptExact.sb`](#def-namelessshapes-keptexact-sb), [`NamelessShapes.KeptExact.BM`](#def-namelessshapes-keptexact-bm).

<a id="def-namelessshapes-keptexact-rho"></a>
**`NamelessShapes.KeptExact.rho`** (line 125). The group `Dih(n) × {1, -1}` as orthogonal matrices.

```lean
def NamelessShapes.KeptExact.rho : {n : ℕ} →
  [NeZero n] → DihedralGroup n × ℤˣ →* ↥(Matrix.orthogonalGroup (Fin (3 + 1)) ℝ) :=
fun {n : ℕ} [NeZero n] ↦
  { toFun := fun (w : DihedralGroup n × ℤˣ) ↦ ⟨NamelessShapes.KeptExact.tt w, NamelessShapes.KeptExact.tt_orth w⟩,
    map_one' := NamelessShapes.KeptExact.rho._proof_2, map_mul' := NamelessShapes.KeptExact.rho._proof_4 }
```

Uses: [`NamelessShapes.KeptExact.tt`](#def-namelessshapes-keptexact-tt).

### File `NamelessShapes/KeptExact.lean`

<a id="def-namelessshapes-keptexact-preservedpolygon"></a>
**`NamelessShapes.KeptExact.PreservedPolygon`** (line 141). **Condition (a) for one number `N`.** There is a 4-polytope `P` with more than `N` vertices, an isomorphism `s` from `G` to `Aut(P)`, a homeomorphism `Θ` from the shape space with names of `P` to `S` with `Θ(s(g) c) = g Θ(c)`, and a list `e_k` (`k` in `ℤ/n`) of `n` different vertices of `P` with `s(g) e_k = e_(θ(g) k)`, such that in each realization `w` of `P` the points `w(e_k)` are the vertices of one face, and this face is projectively equivalent to `p(Θ[w])` with the names.

```lean
def NamelessShapes.KeptExact.PreservedPolygon : {G : Type} →
  [inst : Group G] →
    (S : Type) →
      [TopologicalSpace S] → [MulAction G S] → {n : ℕ} → (G →* DihedralGroup n) → (S → ZMod n → Fin 2 → ℝ) → ℕ → Prop :=
fun {G : Type} [Group G] (S : Type) [TopologicalSpace S] [MulAction G S] {n : ℕ} (th : G →* DihedralGroup n)
    (p : S → ZMod n → Fin 2 → ℝ) (N : ℕ) ↦
  ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ) (s : G ≃* ↥(NamelessShapes.Challenge.Aut v)) (Θ :
    NamelessShapes.Challenge.ShapeSpace v ≃ₜ S) (e : ZMod n → V),
    N < Fintype.card V ∧
      NamelessShapes.Challenge.IsPolytope v ∧
        (∀ (g : G) (w w' : NamelessShapes.Challenge.Realization v),
            NamelessShapes.Challenge.IsRenamed (↑(s g)) w w' →
              Θ (NamelessShapes.Challenge.cls w') = g • Θ (NamelessShapes.Challenge.cls w)) ∧
          (∀ (g : G) (k : ZMod n), ↑(s g) (e k) = e (((NamelessShapes.KeptPolygon.dact n) (th g)) k)) ∧
            ∀ (w : NamelessShapes.Challenge.Realization v),
              NamelessShapes.Challenge.IsMarkedFace (p (Θ (NamelessShapes.Challenge.cls w))) (↑w) e
```

Uses: [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsRenamed`](VERIFY.md#def-namelessshapes-challenge-isrenamed), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.IsMarkedFace`](VERIFY.md#def-namelessshapes-challenge-ismarkedface), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls), [`NamelessShapes.KeptPolygon.dact`](#def-namelessshapes-keptpolygon-dact).

<a id="def-namelessshapes-keptexact-condition"></a>
**`NamelessShapes.KeptExact.Condition`** (line 148). **Condition (b).** There is a homomorphism `χ : G → {1, -1}` such that `(θ, χ)` is injective and each `g ≠ 1` that fixes a point of `S` has `θ(g) ≠ 1`, and `χ(g) = -1` if `θ(g)` is a reflection of the `n`-gon.

```lean
def NamelessShapes.KeptExact.Condition : {G : Type} →
  [inst : Group G] → (S : Type) → [MulAction G S] → {n : ℕ} → (G →* DihedralGroup n) → Prop :=
fun {G : Type} [Group G] (S : Type) [MulAction G S] {n : ℕ} (th : G →* DihedralGroup n) ↦
  ∃ (χ : G →* ℤˣ),
    (Function.Injective fun (g : G) ↦ (th g, χ g)) ∧
      ∀ (g : G), g ≠ 1 → ∀ (y : S), g • y = y → th g ≠ 1 ∧ ∀ (i : ZMod n), th g = DihedralGroup.sr i → χ g = -1
```

### File `NamelessShapes/KeptFaceCentres.lean`

<a id="def-namelessshapes-reflections-centre"></a>
**`NamelessShapes.Reflections.centre`** (line 36). The centre of mass of the points with names in `Z`.

```lean
def NamelessShapes.Reflections.centre : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Finset V → EuclideanSpace ℝ (Fin d) :=
fun {V : Type} {d : ℕ} (w : V → Fin d → ℝ) (Z : Finset V) ↦ (↑Z.card)⁻¹ • ∑ a ∈ Z, NamelessShapes.Challenge.point (w a)
```

Uses: [`NamelessShapes.Challenge.point`](VERIFY.md#def-namelessshapes-challenge-point).

### File `NamelessShapes/KeptLemmas.lean`

<a id="def-namelessshapes-keptexact-regpoint"></a>
**`NamelessShapes.KeptExact.regPoint`** (line 127). The point `u_k = (cos 2πk/n, sin 2πk/n)`, a vertex of the regular `n`-gon.

```lean
def NamelessShapes.KeptExact.regPoint : (n : ℕ) → ZMod n → Fin 2 → ℝ :=
fun (n : ℕ) (k : ZMod n) ↦ ![Real.cos (2 * Real.pi * ↑k.val / ↑n), Real.sin (2 * Real.pi * ↑k.val / ↑n)]
```

<a id="def-namelessshapes-keptexact-turnm"></a>
**`NamelessShapes.KeptExact.turnM`** (line 138). The matrix of the isometry `t(σ)`.

```lean
def NamelessShapes.KeptExact.turnM : {n : ℕ} → [NeZero n] → DihedralGroup n → Matrix (Fin 2) (Fin 2) ℝ :=
fun {n : ℕ} [NeZero n] (x : DihedralGroup n) ↦
  match x with
  | DihedralGroup.r i =>
    !![NamelessShapes.KeptExact.cu i, -NamelessShapes.KeptExact.su i;
      NamelessShapes.KeptExact.su i, NamelessShapes.KeptExact.cu i]
  | DihedralGroup.sr i =>
    !![NamelessShapes.KeptExact.cu i, -NamelessShapes.KeptExact.su i;
      -NamelessShapes.KeptExact.su i, -NamelessShapes.KeptExact.cu i]
```

Uses: [`NamelessShapes.KeptExact.su`](#def-namelessshapes-keptexact-su), [`NamelessShapes.KeptExact.cu`](#def-namelessshapes-keptexact-cu).

### File `NamelessShapes/KeptPolygon.lean`

<a id="def-namelessshapes-keptpolygon-dact"></a>
**`NamelessShapes.KeptPolygon.dact`** (line 47). The element of the dihedral group as a permutation of `ZMod n`: the rotation `r i` is `k ↦ k + i`, the reflection `sr i` is `k ↦ - k - i`.

```lean
def NamelessShapes.KeptPolygon.dact : (n : ℕ) → DihedralGroup n →* Equiv.Perm (ZMod n) :=
fun (n : ℕ) ↦
  {
    toFun := fun (g : DihedralGroup n) ↦
      match g with
      | DihedralGroup.r i => Equiv.addRight i
      | DihedralGroup.sr i => Equiv.trans (Equiv.neg (ZMod n)) (Equiv.addRight (-i)),
    map_one' := NamelessShapes.KeptPolygon.dact._proof_1 n, map_mul' := NamelessShapes.KeptPolygon.dact._proof_2 n }
```

<a id="def-namelessshapes-keptpolygon-ispolygon"></a>
**`NamelessShapes.KeptPolygon.IsPolygon`** (line 339). A convex `n`-gon in the plane whose vertices have the names `ℤ/n` in cyclic order: the sets `{k, k+1}` are faces (edges).

```lean
def NamelessShapes.KeptPolygon.IsPolygon : (n : ℕ) → (ZMod n → Fin 2 → ℝ) → Prop :=
fun (n : ℕ) (F : ZMod n → Fin 2 → ℝ) ↦
  NamelessShapes.Challenge.IsPolytope F ∧ ∀ (k : ZMod n), NamelessShapes.Challenge.IsFace F {k, k + 1}
```

Uses: [`NamelessShapes.Challenge.IsFace`](VERIFY.md#def-namelessshapes-challenge-isface), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope).

### File `NamelessShapes/KeptTable.lean`

<a id="def-namelessshapes-keptexact-sa"></a>
**`NamelessShapes.KeptExact.sa`** (line 46). The number `1` for the sign `1` and `0` for the sign `-1`.

```lean
def NamelessShapes.KeptExact.sa : ℤˣ → ℝ :=
fun (e : ℤˣ) ↦ if e = 1 then 1 else 0
```

<a id="def-namelessshapes-keptexact-sb"></a>
**`NamelessShapes.KeptExact.sb`** (line 47). The number `0` for the sign `1` and `1` for the sign `-1`.

```lean
def NamelessShapes.KeptExact.sb : ℤˣ → ℝ :=
fun (e : ℤˣ) ↦ if e = 1 then 0 else 1
```

### File `NamelessShapes/LargeLayoutHosts.lean`

<a id="def-namelessshapes-largelayouthosts-puthost"></a>
**`NamelessShapes.LargeLayoutHosts.putHost`** (line 347). The system of hosts with the host at `o₀` replaced by `R`.

```lean
def NamelessShapes.LargeLayoutHosts.putHost : {r n : ℕ} →
  {G V : Type} →
    [inst : Group G] →
      [inst_1 : MulAction G V] →
        [inst_2 : Fintype V] →
          {S : Set (Fin n → ℝ)} →
            [inst_3 : MulAction G ↑S] →
              {X : ↑S → V → Fin (r + 3 + 1) → ℝ} →
                {V0 : Set V} →
                  {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ)} →
                    {D : PL.N2.CutData G X V0} →
                      {ω N : ℕ} →
                        (H : PL.N2.HostSys ρ D ω N) →
                          (o₀ : H.O) →
                            PL.N2.Hosts S (PL.N2.hv D ω (H.base o₀))
                                (fun (p : ↑(PL.N2.IN D (H.base o₀))) (y : ↑S) ↦ PL.N2.fm ρ D (↑p) y) N →
                              PL.N2.HostSys ρ D ω N :=
fun {r n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G ↑S]
    {X : ↑S → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V} {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ)}
    {D : PL.N2.CutData G X V0} {ω N : ℕ} (H : PL.N2.HostSys ρ D ω N) (o₀ : H.O)
    (R :
      PL.N2.Hosts S (PL.N2.hv D ω (H.base o₀)) (fun (p : ↑(PL.N2.IN D (H.base o₀))) (y : ↑S) ↦ PL.N2.fm ρ D (↑p) y) N) ↦
  { O := H.O, fO := H.fO, base := H.base, base_mem := NamelessShapes.LargeLayoutHosts.putHost._proof_1 H,
    orb := NamelessShapes.LargeLayoutHosts.putHost._proof_2 H,
    orb_uniq := NamelessShapes.LargeLayoutHosts.putHost._proof_3 H, host := Function.update H.host o₀ R }
```

Uses: [`PL.N2.HostSys`](#def-pl-n2-hostsys), [`PL.N2.fm`](#def-pl-n2-fm), [`PL.N2.CutData`](#def-pl-n2-cutdata), [`PL.N2.IN`](#def-pl-n2-in), [`PL.N2.hv`](#def-pl-n2-hv), [`PL.N2.Hosts`](#def-pl-n2-hosts), [`PL.N2.FN`](#def-pl-n2-fn).

<a id="def-namelessshapes-largelayouthosts-largehosts"></a>
**`NamelessShapes.LargeLayoutHosts.LargeHosts`** (line 463). **Section 4.2, first paragraph**, for the cuts `D` and the integer `ω`: there are hosts, and for any hosts `H₁` and each orbit `o₀` there are numbers `f`, `k`, `N₀` such that for each `N ≥ N₀` the family at `v₀ = H₁.base o₀` has hosts `R` with more than `N` vertices and with a large layout with the numbers `(N, k, f)`; with these hosts at `v₀` the polytopes `P_y` exist, `s` is injective, all `F(t,c,J)` are facets of `P`, and the equation (4.1), its converse and the Steps 4.a to 4.e hold at each point `y₀`.

```lean
def NamelessShapes.LargeLayoutHosts.LargeHosts : {r n : ℕ} →
  {G V : Type} →
    [inst : Group G] →
      [Fintype G] →
        [inst_2 : MulAction G V] →
          [inst_3 : Fintype V] →
            {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} →
              [inst_4 : MulAction G ↑(PT4.Ari.Basic E0 H0)] →
                {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (r + 3 + 1) → ℝ} →
                  {V0 : Set V} →
                    {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ)} →
                      PL.N2.Carrier ρ X V0 → PL.N2.CutData G X V0 → ℕ → Prop :=
fun {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)}
    [MulAction G ↑(PT4.Ari.Basic E0 H0)] {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V}
    {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ)} (C : PL.N2.Carrier ρ X V0) (D : PL.N2.CutData G X V0)
    (ω : ℕ) ↦
  Nonempty (PL.N2.HostSys ρ D ω 0) ∧
    ∀ (H₁ : PL.N2.HostSys ρ D ω 0) (o₀ : H₁.O),
      ∃ (f : ℕ) (k : ℕ) (N₀ : ℕ),
        1 ≤ f ∧
          ∀ (N : ℕ),
            N₀ ≤ N →
              ∃ (R :
                PL.N2.Hosts (PT4.Ari.Basic E0 H0) (PL.N2.hv D ω (H₁.base o₀))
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
                              ∃ (o : Option ↑(PL.N2.IN D ((NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R).base o₀))),
                                φ = Sum.inl o)
                            ((NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R).host o₀).inc h.N k h.f a b s s' ∧
                          Nonempty (PL.N2.Glued (NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R)) ∧
                            Function.Injective (PL.N2.sg C (NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R)) ∧
                              ∀ (P : PL.N2.Glued (NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R)),
                                (∀
                                    (φ :
                                      Option ↑(PL.N2.IN D ((NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R).base o₀)) ⊕
                                        ((NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R).host o₀).K)
                                    (t : Fin (h.N + 101 + h.f)) (c : Fin (h.N + 101)) (J : Finset (Fin r)),
                                    MarkedFacets.LargeLayouts.ContainsCorner
                                        ((NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R).host o₀).inc a b s s' φ t c
                                        J →
                                      ∃ (q : ((NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R).host o₀).K),
                                        φ = Sum.inr q ∧
                                          ∀ (g : G) (y : ↑(PT4.Ari.Basic E0 H0)),
                                            PT4Fin.IsFacet (P.P y)
                                              (PL.N2.FQ (NamelessShapes.LargeLayoutHosts.putHost H₁ o₀ R) g o₀ q)) ∧
                                  ∀ (y₀ : ↑(PT4.Ari.Basic E0 H0)),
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

Uses: [`PL.N2.Ex.Host.nA`](#def-pl-n2-ex-host-na), [`PT4.Ari.Basic`](#def-pt4-ari-basic), [`PL.N2.Ex.Host.U`](#def-pl-n2-ex-host-u), [`PL.N2.Glued`](#def-pl-n2-glued), [`PL.N2.Ex.Host`](#def-pl-n2-ex-host), [`PT4Fin.IsFacet`](#def-pt4fin-isfacet), [`PL.N2.HostSys`](#def-pl-n2-hostsys), [`PL.N2.fm`](#def-pl-n2-fm), [`PL.N2.CutData`](#def-pl-n2-cutdata), [`PL.N2.Ex.Large`](#def-pl-n2-ex-large), [`PL.N2.Hosts`](#def-pl-n2-hosts), [`PL.N2.FQ`](#def-pl-n2-fq), [`MarkedFacets.LargeLayouts.IsLargeLayout`](#def-markedfacets-largelayouts-islargelayout), [`PL.N2.Nm`](#def-pl-n2-nm), [`NamelessShapes.Remarks.SectionFourTwo`](#def-namelessshapes-remarks-sectionfourtwo), [`PL.N2.IN`](#def-pl-n2-in), [`PL.N2.Carrier`](#def-pl-n2-carrier), [`PL.N2.hv`](#def-pl-n2-hv), [`PL.N2.sg`](#def-pl-n2-sg), [`MarkedFacets.LargeLayouts.ContainsCorner`](#def-markedfacets-largelayouts-containscorner), [`NamelessShapes.LargeLayoutHosts.putHost`](#def-namelessshapes-largelayouthosts-puthost), [`PL.N2.Ex.Host.nB`](#def-pl-n2-ex-host-nb), [`PL.N2.FN`](#def-pl-n2-fn).

### File `NamelessShapes/MirrorDimensionFour.lean`

<a id="def-namelessshapes-reflections-tri"></a>
**`NamelessShapes.Reflections.tri`** (line 100). The vertices (0,0), (1,0), (0,1) of a triangle.

```lean
def NamelessShapes.Reflections.tri : Fin 3 → Fin 2 → ℝ :=
![![0, 0], ![1, 0], ![0, 1]]
```

<a id="def-namelessshapes-reflections-tritri"></a>
**`NamelessShapes.Reflections.triTri`** (line 103). The nine points (t_i, t_j) of ℝ^4, where t_0, t_1, t_2 are the vertices of the triangle.

```lean
def NamelessShapes.Reflections.triTri : Fin 3 × Fin 3 → Fin 4 → ℝ :=
fun (p : Fin 3 × Fin 3) ↦
  ![NamelessShapes.Reflections.tri p.1 0, NamelessShapes.Reflections.tri p.1 1, NamelessShapes.Reflections.tri p.2 0,
    NamelessShapes.Reflections.tri p.2 1]
```

Uses: [`NamelessShapes.Reflections.tri`](#def-namelessshapes-reflections-tri).

### File `NamelessShapes/PentagonStretching.lean`

<a id="def-namelessshapes-remarks-pent"></a>
**`NamelessShapes.Remarks.pent`** (line 41). The pentagon of Figure 16, with the part below the line `x₂ = 0` stretched by the factor `l`.

```lean
def NamelessShapes.Remarks.pent : ℝ → Fin 5 → Fin 2 → ℝ :=
fun (l : ℝ) ↦ ![![-1.4, 0], ![-0.5, 0.9], ![1, 0.6], ![1, -0.6 * l], ![-0.5, -0.9 * l]]
```

<a id="def-namelessshapes-remarks-flip2"></a>
**`NamelessShapes.Remarks.flip2`** (line 44). The reflection in the dotted line.

```lean
def NamelessShapes.Remarks.flip2 : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ :=
LinearMap.pi ![LinearMap.proj 0, -LinearMap.proj 1]
```

<a id="def-namelessshapes-remarks-swap5"></a>
**`NamelessShapes.Remarks.swap5`** (line 47). The permutation of the names: `1 ↔ 4`, `2 ↔ 3`.

```lean
def NamelessShapes.Remarks.swap5 : Equiv.Perm (Fin 5) :=
Equiv.swap 1 4 * Equiv.swap 2 3
```

### File `NamelessShapes/PolarAlternatives.lean`

<a id="def-namelessshapes-remarks-ispolar"></a>
**`NamelessShapes.Remarks.IsPolar`** (line 49). The points `u A`, one for each facet `A` of `P`, are the solutions of `⟨u A, x - p⟩ ≤ 1` on `P` with equality exactly at the vertices of `A`: they are the vertices of the polar polytope of `P` with respect to the point `p`.

```lean
def NamelessShapes.Remarks.IsPolar : {V : Type} →
  {d : ℕ} →
    (v : V → Fin d → ℝ) → (Fin d → ℝ) → ({ A : Set V // NamelessShapes.Challenge.IsFacet v A } → Fin d → ℝ) → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (p : Fin d → ℝ)
    (u : { A : Set V // NamelessShapes.Challenge.IsFacet v A } → Fin d → ℝ) ↦
  ∀ (A : { A : Set V // NamelessShapes.Challenge.IsFacet v A }) (a : V),
    ∑ k : Fin d, u A k * (v a k - p k) ≤ 1 ∧ (∑ k : Fin d, u A k * (v a k - p k) = 1 ↔ a ∈ ↑A)
```

Uses: [`NamelessShapes.Challenge.IsFacet`](VERIFY.md#def-namelessshapes-challenge-isfacet).

<a id="def-namelessshapes-remarks-facetcase"></a>
**`NamelessShapes.Remarks.FacetCase`** (line 53). Alternative (i) of Theorem E for the polytope `v` and the permutation `s` of the names.

```lean
def NamelessShapes.Remarks.FacetCase : {d : ℕ} → {U : Type} → (U → Fin d → ℝ) → Equiv.Perm U → Prop :=
fun {d : ℕ} {U : Type} (v : U → Fin d → ℝ) (s : Equiv.Perm U) ↦
  ∃ (A : Set U), NamelessShapes.Challenge.IsFacet v A ∧ ⇑s '' A ≠ A ∧ ∀ (a : U), a ∈ A ∨ a ∈ ⇑s '' A
```

Uses: [`NamelessShapes.Challenge.IsFacet`](VERIFY.md#def-namelessshapes-challenge-isfacet).

<a id="def-namelessshapes-remarks-vertexcase"></a>
**`NamelessShapes.Remarks.VertexCase`** (line 56). Alternative (ii) of Theorem E for the polytope `v` and the permutation `s` of the names.

```lean
def NamelessShapes.Remarks.VertexCase : {d : ℕ} → {U : Type} → (U → Fin d → ℝ) → Equiv.Perm U → Prop :=
fun {d : ℕ} {U : Type} (v : U → Fin d → ℝ) (s : Equiv.Perm U) ↦
  ∃ (a : U), s a ≠ a ∧ ∀ (Z : Set U), NamelessShapes.Challenge.IsFacet v Z → a ∈ Z ∨ s a ∈ Z
```

Uses: [`NamelessShapes.Challenge.IsFacet`](VERIFY.md#def-namelessshapes-challenge-isfacet).

### File `NamelessShapes/PolytopeIsUnion.lean`

<a id="def-namelessshapes-polytopeisunion-hostform"></a>
**`NamelessShapes.PolytopeIsUnion.hostForm`** (line 71). The facet forms of the host at the vertex `base o`, at the point `y`: `-h`, the forms `p` and the forms `q_k`.

```lean
def NamelessShapes.PolytopeIsUnion.hostForm : {m n : ℕ} →
  {G V : Type} →
    [inst : Group G] →
      [inst_1 : MulAction G V] →
        [inst_2 : Fintype V] →
          {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} →
            [inst_3 : MulAction G ↑(PT4.Ari.Basic E0 H0)] →
              {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ} →
                {V0 : Set V} →
                  {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)} →
                    {D : PL.N2.CutData G X V0} →
                      {ω N : ℕ} →
                        (H : PL.N2.HostSys ρ D ω N) →
                          ↑(PT4.Ari.Basic E0 H0) →
                            (o : H.O) →
                              Option ↑(PL.N2.IN D (H.base o)) ⊕ (H.host o).K → Module.Dual ℝ (PT4Fin.Eh (m + 1)) :=
fun {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)}
    [MulAction G ↑(PT4.Ari.Basic E0 H0)] {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ} {V0 : Set V}
    {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)} {D : PL.N2.CutData G X V0} {ω N : ℕ}
    (H : PL.N2.HostSys ρ D ω N) (y : ↑(PT4.Ari.Basic E0 H0)) (o : H.O) ↦
  Sum.elim
    (fun (i : Option ↑(PL.N2.IN D (H.base o))) ↦
      i.elim (-PL.N2.hv D ω (H.base o) y) fun (p : ↑(PL.N2.IN D (H.base o))) ↦ PL.N2.fm ρ D (↑p) y)
    ((H.host o).q y)
```

Uses: [`PT4.Ari.Basic`](#def-pt4-ari-basic), [`PL.N2.HostSys`](#def-pl-n2-hostsys), [`PL.N2.fm`](#def-pl-n2-fm), [`PL.N2.CutData`](#def-pl-n2-cutdata), [`PL.N2.Hosts`](#def-pl-n2-hosts), [`PL.N2.IN`](#def-pl-n2-in), [`PT4Fin.Eh`](#def-pt4fin-eh), [`PL.N2.hv`](#def-pl-n2-hv), [`PL.N2.FN`](#def-pl-n2-fn).

<a id="def-namelessshapes-polytopeisunion-hostr"></a>
**`NamelessShapes.PolytopeIsUnion.hostR`** (line 75). The host `R_{gv}[y] = g R_v[g⁻¹y]`, `v = base o`: the points `x` such that `g⁻¹x` satisfies the facet inequalities of `R_v[g⁻¹y]`.

```lean
def NamelessShapes.PolytopeIsUnion.hostR : {m n : ℕ} →
  {G V : Type} →
    [inst : Group G] →
      [inst_1 : MulAction G V] →
        [inst_2 : Fintype V] →
          {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} →
            [inst_3 : MulAction G ↑(PT4.Ari.Basic E0 H0)] →
              {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ} →
                {V0 : Set V} →
                  {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)} →
                    {D : PL.N2.CutData G X V0} →
                      {ω N : ℕ} →
                        (H : PL.N2.HostSys ρ D ω N) → ↑(PT4.Ari.Basic E0 H0) → G → H.O → Set (Fin (m + 1) → ℝ) :=
fun {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)}
    [MulAction G ↑(PT4.Ari.Basic E0 H0)] {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ} {V0 : Set V}
    {ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)} {D : PL.N2.CutData G X V0} {ω N : ℕ}
    (H : PL.N2.HostSys ρ D ω N) (y : ↑(PT4.Ari.Basic E0 H0)) (g : G) (o : H.O) ↦
  {x : Fin (m + 1) → ℝ |
    ∀ (φ : Option ↑(PL.N2.IN D (H.base o)) ⊕ (H.host o).K),
      0 ≤ (NamelessShapes.PolytopeIsUnion.hostForm H (g⁻¹ • y) o φ) (1, (↑(ρ g⁻¹)).mulVec x)}
```

Uses: [`PT4.Ari.Basic`](#def-pt4-ari-basic), [`PL.N2.HostSys`](#def-pl-n2-hostsys), [`PL.N2.fm`](#def-pl-n2-fm), [`PL.N2.CutData`](#def-pl-n2-cutdata), [`NamelessShapes.PolytopeIsUnion.hostForm`](#def-namelessshapes-polytopeisunion-hostform), [`PL.N2.Hosts`](#def-pl-n2-hosts), [`PL.N2.IN`](#def-pl-n2-in), [`PT4Fin.Eh`](#def-pt4fin-eh), [`PL.N2.hv`](#def-pl-n2-hv), [`PL.N2.FN`](#def-pl-n2-fn).

### File `NamelessShapes/PrintedStatements.lean`

<a id="def-namelessshapes-challenge-islinearreflection"></a>
**`NamelessShapes.Challenge.IsLinearReflection`** (line 107). The word "reflection" of Section 4.3, for a finite group of matrices that need not be orthogonal: a linear bijection `A` of `ℝ^d`, not the identity, that fixes each point of a hyperplane through `0`.

```lean
def NamelessShapes.Challenge.IsLinearReflection : {d : ℕ} → ((Fin d → ℝ) ≃ₗ[ℝ] Fin d → ℝ) → Prop :=
fun {d : ℕ} (A : (Fin d → ℝ) ≃ₗ[ℝ] Fin d → ℝ) ↦
  A ≠ 1 ∧ ∃ (a : Fin d → ℝ), a ≠ 0 ∧ ∀ (x : Fin d → ℝ), ∑ k : Fin d, a k * x k = 0 → A x = x
```

<a id="def-namelessshapes-challenge-isregularinrealization"></a>
**`NamelessShapes.Challenge.IsRegularInRealization`** (line 112). "Regular in the coordinates of the realization": the function `f` is on all realizations of `v` one quotient of two polynomials with rational coefficients in the coordinates of the realization, and the denominator has no zero there.

```lean
def NamelessShapes.Challenge.IsRegularInRealization : {V : Type} →
  {d : ℕ} → (v : V → Fin d → ℝ) → (NamelessShapes.Challenge.Realization v → ℝ) → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (f : NamelessShapes.Challenge.Realization v → ℝ) ↦
  ∃ (p : MvPolynomial (V × Fin d) ℚ) (q : MvPolynomial (V × Fin d) ℚ),
    ∀ (w : NamelessShapes.Challenge.Realization v),
      (MvPolynomial.aeval fun (a : V × Fin d) ↦ ↑w a.1 a.2) q ≠ 0 ∧
        f w =
          (MvPolynomial.aeval fun (a : V × Fin d) ↦ ↑w a.1 a.2) p /
            (MvPolynomial.aeval fun (a : V × Fin d) ↦ ↑w a.1 a.2) q
```

Uses: [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope).

<a id="def-namelessshapes-challenge-isregularinbothdirections"></a>
**`NamelessShapes.Challenge.IsRegularInBothDirections`** (line 118). "Regular in both directions": the coordinates of `Θ([w])` are regular in the coordinates of the realization `w`, and there are realizations `W(y)` in the classes `Θ⁻¹(y)` whose coordinates are regular functions of `y ∈ S`.

```lean
def NamelessShapes.Challenge.IsRegularInBothDirections : {V ν : Type} →
  {d : ℕ} → {v : V → Fin d → ℝ} → {S : Set (ν → ℝ)} → NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑S → Prop :=
fun {V ν : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)} (Θ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑S) ↦
  (∀ (k : ν),
      NamelessShapes.Challenge.IsRegularInRealization v fun (w : NamelessShapes.Challenge.Realization v) ↦
        ↑(Θ (NamelessShapes.Challenge.cls w)) k) ∧
    ∃ (W : ↑S → NamelessShapes.Challenge.Realization v),
      (∀ (y : ↑S), NamelessShapes.Challenge.cls (W y) = Θ.symm y) ∧
        ∀ (a : V) (k : Fin d), NamelessShapes.Challenge.IsRegular fun (y : ↑S) ↦ ↑(W y) a k
```

Uses: [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsRegular`](VERIFY.md#def-namelessshapes-challenge-isregular), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsRegularInRealization`](#def-namelessshapes-challenge-isregularinrealization), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls).

<a id="def-namelessshapes-challenge-hasleastfield"></a>
**`NamelessShapes.Challenge.HasLeastField`** (line 123). "The least field of realization `K`": for each subfield `L` of `ℝ` there is a realization with all coordinates in `L` if and only if `K ⊆ L`.

```lean
def NamelessShapes.Challenge.HasLeastField : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Subfield ℝ → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (K : Subfield ℝ) ↦
  ∀ (L : Subfield ℝ), (∃ (w : NamelessShapes.Challenge.Realization v), ∀ (a : V) (k : Fin d), ↑w a k ∈ L) ↔ K ≤ L
```

Uses: [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope).

<a id="def-namelessshapes-challenge-theorem-4-3-printed"></a>
**`NamelessShapes.Challenge.Theorem_4_3_printed`** (line 127). **Theorem 4.3, as printed.** "Let `d ≥ 4`, let `K = ℚ(κ₁)` be a real number field, and let `G` be a finite subgroup of `GL_d(K)`.

```lean
def NamelessShapes.Challenge.Theorem_4_3_printed : Prop :=
∀ (d : ℕ),
  4 ≤ d →
    ∀ (G : Type) [inst : Group G] [Finite G] (κ : ℝ),
      IsAlgebraic ℚ κ →
        ∀ (A : G →* (Fin d → ℝ) ≃ₗ[ℝ] Fin d → ℝ),
          Function.Injective ⇑A →
            (∀ (g : G) (k i : Fin d), (A g) (Pi.single k 1) i ∈ ℚ⟮κ⟯) →
              ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [inst_3 : MulAction G ↑S],
                NamelessShapes.Challenge.IsBasic S →
                  S.Nonempty →
                    (∀ (g : G) (k : ν), NamelessShapes.Challenge.IsRegular fun (y : ↑S) ↦ ↑(g • y) k) →
                      (∀ (g : G), NamelessShapes.Challenge.IsLinearReflection (A g) → ∀ (y : ↑S), g • y ≠ y) →
                        ∀ (J : Type) [Finite J] [inst_5 : MulAction G J],
                          (∀ (h : G) (j : J), h • j = j → h = 1) →
                            ∀ (I : J → Type) [∀ (j : J), Finite (I j)] (r : J → ℕ) (φ : (j : J) → I j → Fin (r j) → ℝ),
                              (∀ (j : J), r j < d) →
                                (∀ (j : J), NamelessShapes.Challenge.IsPolytope (φ j)) →
                                  ∀ (F : (j : J) → ↑S → NamelessShapes.Challenge.Realization (φ j)),
                                    (∀ (j : J) (i : I j) (a : Fin (r j)),
                                        NamelessShapes.Challenge.IsRegular fun (y : ↑S) ↦ ↑(F j y) i a) →
                                      ∀ (eI : ∀ (h : G) (j : J), I (h • j) = I j)
                                        (er : ∀ (h : G) (j : J), r (h • j) = r j),
                                        (∀ (h : G) (j : J) (i : I (h • j)) (a : Fin (r (h • j))),
                                            φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a)) →
                                          (∀ (h : G) (j : J) (y : ↑S) (i : I (h • j)) (a : Fin (r (h • j))),
                                              ↑(F (h • j) (h • y)) i a =
                                                ↑(F j y) (cast (eI h j) i) (Fin.cast (er h j) a)) →
                                            ∀ (N : ℕ),
                                              ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s :
                                                G ≃* ↥(NamelessShapes.Challenge.Aut v)) (Θ :
                                                NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑S) (W :
                                                ↑S → NamelessShapes.Challenge.Realization v) (e : (j : J) → I j → V),
                                                N < Fintype.card V ∧
                                                  NamelessShapes.Challenge.IsPolytope v ∧
                                                    ((∀ (g : G) (w w' : NamelessShapes.Challenge.Realization v),
                                                          NamelessShapes.Challenge.IsRenamed (↑(s g)) w w' →
                                                            Θ (NamelessShapes.Challenge.cls w') =
                                                              g • Θ (NamelessShapes.Challenge.cls w)) ∧
                                                        (∀ (y : ↑S), Θ (NamelessShapes.Challenge.cls (W y)) = y) ∧
                                                          ∀ (g : G) (y : ↑S) (a : V),
                                                            (A g) (↑(W y) a) = ↑(W (g • y)) (↑(s g) a)) ∧
                                                      ((∀ (i j : J),
                                                            i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧
                                                          (∀ (h : G) (j : J) (i : I (h • j)),
                                                              e (h • j) i = ↑(s h) (e j (cast (eI h j) i))) ∧
                                                            (∀ (w : NamelessShapes.Challenge.Realization v) (j : J),
                                                                NamelessShapes.Challenge.IsMarkedFace
                                                                  (↑(F j (Θ (NamelessShapes.Challenge.cls w)))) (↑w)
                                                                  (e j)) ∧
                                                              NamelessShapes.Challenge.VertexFixingIsIdentity v) ∧
                                                        ((∀ (k : ν),
                                                              NamelessShapes.Challenge.IsRegularInRealization v
                                                                fun (w : NamelessShapes.Challenge.Realization v) ↦
                                                                ↑(Θ (NamelessShapes.Challenge.cls w)) k) ∧
                                                            (NamelessShapes.Challenge.IsRegularInRealization v
                                                                fun (x : NamelessShapes.Challenge.Realization v) ↦ κ) ∧
                                                              ∀ (a : V) (k : Fin d),
                                                                ∃ (p : MvPolynomial (ν ⊕ Unit) ℚ) (q :
                                                                  MvPolynomial (ν ⊕ Unit) ℚ),
                                                                  ∀ (y : ↑S),
                                                                    (MvPolynomial.aeval
                                                                            (Sum.elim ↑y fun (x : Unit) ↦ κ))
                                                                          q ≠
                                                                        0 ∧
                                                                      ↑(W y) a k =
                                                                        (MvPolynomial.aeval
                                                                              (Sum.elim ↑y fun (x : Unit) ↦ κ))
                                                                            p /
                                                                          (MvPolynomial.aeval
                                                                              (Sum.elim ↑y fun (x : Unit) ↦ κ))
                                                                            q) ∧
                                                          (∀ (L : Subfield ℝ),
                                                              (∀ (w₀ : NamelessShapes.Challenge.Realization v),
                                                                  (∃ (w : NamelessShapes.Challenge.Realization v),
                                                                      NamelessShapes.Challenge.cls w =
                                                                          NamelessShapes.Challenge.cls w₀ ∧
                                                                        ∀ (a : V) (k : Fin d), ↑w a k ∈ L) ↔
                                                                    κ ∈ L ∧
                                                                      ∀ (k : ν),
                                                                        ↑(Θ (NamelessShapes.Challenge.cls w₀)) k ∈ L) ∧
                                                                (∀ (w₀ : NamelessShapes.Challenge.Realization v),
                                                                    (∃ (w : NamelessShapes.Challenge.Realization v),
                                                                        NamelessShapes.Challenge.cls₀ w =
                                                                            NamelessShapes.Challenge.cls₀ w₀ ∧
                                                                          ∀ (a : V) (k : Fin d), ↑w a k ∈ L) ↔
                                                                      κ ∈ L ∧
                                                                        ∀ (k : ν),
                                                                          ↑(Θ (NamelessShapes.Challenge.cls w₀)) k ∈
                                                                            L) ∧
                                                                  ∀ (g : G) (y : ↑S),
                                                                    (∀ (k : ν), ↑(g • y) k ∈ L) ↔ ∀ (k : ν), ↑y k ∈ L) ∧
                                                            ((NamelessShapes.Challenge.IsRegular fun (x : ↑S) ↦ κ) →
                                                              NamelessShapes.Challenge.IsRegularInBothDirections Θ)
```

Uses: [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsRegular`](VERIFY.md#def-namelessshapes-challenge-isregular), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.VertexFixingIsIdentity`](VERIFY.md#def-namelessshapes-challenge-vertexfixingisidentity), [`NamelessShapes.Challenge.IsRenamed`](VERIFY.md#def-namelessshapes-challenge-isrenamed), [`NamelessShapes.Challenge.IsRegularInBothDirections`](#def-namelessshapes-challenge-isregularinbothdirections), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.IsMarkedFace`](VERIFY.md#def-namelessshapes-challenge-ismarkedface), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsBasic`](VERIFY.md#def-namelessshapes-challenge-isbasic), [`NamelessShapes.Challenge.cls₀`](VERIFY.md#def-namelessshapes-challenge-cls-sub0), [`NamelessShapes.Challenge.IsLinearReflection`](#def-namelessshapes-challenge-islinearreflection), [`NamelessShapes.Challenge.IsRegularInRealization`](#def-namelessshapes-challenge-isregularinrealization), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls), [`NamelessShapes.Challenge.ShapeSpace₀`](VERIFY.md#def-namelessshapes-challenge-shapespace-sub0).

<a id="def-namelessshapes-challenge-corollary-4-4-printed"></a>
**`NamelessShapes.Challenge.Corollary_4_4_printed`** (line 168). **Corollary 4.4, as printed.** "Let `d ≥ 4`, let `K` be a real number field, and let `G` be a finite subgroup of `GL_d(K)` that contains no reflection.

```lean
def NamelessShapes.Challenge.Corollary_4_4_printed : Prop :=
∀ (d : ℕ),
  4 ≤ d →
    ∀ (G : Type) [inst : Group G] [Finite G] (K : Subfield ℝ) [FiniteDimensional ℚ ↥K]
      (A : G →* (Fin d → ℝ) ≃ₗ[ℝ] Fin d → ℝ),
      Function.Injective ⇑A →
        (∀ (g : G) (k i : Fin d), (A g) (Pi.single k 1) i ∈ K) →
          (∀ (g : G), ¬NamelessShapes.Challenge.IsLinearReflection (A g)) →
            ∀ (N : ℕ),
              ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* ↥(NamelessShapes.Challenge.Aut v)),
                N < Fintype.card V ∧
                  NamelessShapes.Challenge.IsPolytope v ∧
                    Subsingleton (NamelessShapes.Challenge.ShapeSpace v) ∧
                      NamelessShapes.Challenge.HasLeastField v K ∧
                        ∃ (w : NamelessShapes.Challenge.Realization v),
                          (∀ (a : V) (k : Fin d), ↑w a k ∈ K) ∧ ∀ (g : G) (a : V), (A g) (↑w a) = ↑w (↑(s g) a)
```

Uses: [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.HasLeastField`](#def-namelessshapes-challenge-hasleastfield), [`NamelessShapes.Challenge.IsLinearReflection`](#def-namelessshapes-challenge-islinearreflection).

<a id="def-namelessshapes-challenge-corollary-4-5-printed"></a>
**`NamelessShapes.Challenge.Corollary_4_5_printed`** (line 180). **Corollary 4.5, as printed.** "Let `G` be a finite group, let `K` be a real number field, and let `d ≥ max(4, |G| - 1)`.

```lean
def NamelessShapes.Challenge.Corollary_4_5_printed : Prop :=
∀ (G : Type) [inst : Group G] [Finite G] (K : Subfield ℝ) [FiniteDimensional ℚ ↥K] (d : ℕ),
  max 4 (Nat.card G - 1) ≤ d →
    ∀ (N : ℕ),
      ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ),
        N < Fintype.card V ∧
          NamelessShapes.Challenge.IsPolytope v ∧
            Subsingleton (NamelessShapes.Challenge.ShapeSpace v) ∧
              Nonempty (G ≃* ↥(NamelessShapes.Challenge.Aut v)) ∧ NamelessShapes.Challenge.HasLeastField v K
```

Uses: [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.HasLeastField`](#def-namelessshapes-challenge-hasleastfield).

<a id="def-namelessshapes-challenge-corollary-4-6-printed"></a>
**`NamelessShapes.Challenge.Corollary_4_6_printed`** (line 189). **Corollary 4.6, as printed.** "Let `r ≥ 3`, and let `K` be a real number field.

```lean
def NamelessShapes.Challenge.Corollary_4_6_printed : Prop :=
∀ (r : ℕ),
  3 ≤ r →
    ∀ (K : Subfield ℝ) [FiniteDimensional ℚ ↥K],
      IsLeast
          {d : ℕ |
            ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ),
              NamelessShapes.Challenge.IsPolytope v ∧
                Subsingleton (NamelessShapes.Challenge.ShapeSpace v) ∧
                  (∃ (φ : (Fin r → ℤˣ) →* ↥(NamelessShapes.Challenge.Aut v)), Function.Injective ⇑φ) ∧
                    NamelessShapes.Challenge.HasLeastField v K}
          (r + 1) ∧
        ∀ (N : ℕ),
          ∃ (V : Type) (x : Fintype V) (v : V → Fin (r + 1) → ℝ),
            N < Fintype.card V ∧
              NamelessShapes.Challenge.IsPolytope v ∧
                Subsingleton (NamelessShapes.Challenge.ShapeSpace v) ∧
                  Nonempty ((Fin r → ℤˣ) ≃* ↥(NamelessShapes.Challenge.Aut v)) ∧
                    NamelessShapes.Challenge.HasLeastField v K
```

Uses: [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.HasLeastField`](#def-namelessshapes-challenge-hasleastfield).

### File `NamelessShapes/PyramidsOverMarkedFaces.lean`

<a id="def-namelessshapes-remarks-pyrs"></a>
**`NamelessShapes.Remarks.pyrs`** (line 40). The repeated pyramid in `ℝ^D` over the points `F i` of `ℝ^r`: the points `(F i, 0)`, and the unit vectors of the new coordinates `r + 1, …, D` as apexes.

```lean
def NamelessShapes.Remarks.pyrs : {I : Type} → {r : ℕ} → (D : ℕ) → (I → Fin r → ℝ) → I ⊕ Fin (D - r) → Fin D → ℝ :=
fun {I : Type} {r : ℕ} (D : ℕ) (F : I → Fin r → ℝ) (x : I ⊕ Fin (D - r)) (x_1 : Fin D) ↦
  match x, x_1 with
  | Sum.inl i, a => if h : ↑a < r then F i ⟨↑a, h⟩ else 0
  | Sum.inr k, a => if ↑a = r + ↑k then 1 else 0
```

<a id="def-namelessshapes-remarks-facetstatementd"></a>
**`NamelessShapes.Remarks.FacetStatementD`** (line 261). `StatementD d condition`, word for word, with `r j + 1 = d` in place of `r j < d`: all marked faces have the dimension `d - 1`.

```lean
def NamelessShapes.Remarks.FacetStatementD : ℕ → Prop → Prop :=
fun (d : ℕ) (condition : Prop) ↦
  ∀ (G : Type) [inst : Group G] [Finite G] (ρ : G →* NamelessShapes.Challenge.O d),
    Function.Injective ⇑ρ →
      ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [inst_3 : MulAction G ↑S],
        NamelessShapes.Challenge.IsBasic S →
          S.Nonempty →
            NamelessShapes.Challenge.ActsByBasicMaps G S →
              (condition → ∀ (g : G), NamelessShapes.Challenge.IsReflection (ρ g) → ∀ (y : ↑S), g • y ≠ y) →
                ∀ (J : Type) [Finite J] [inst_5 : MulAction G J],
                  (∀ (h : G) (j : J), h • j = j → h = 1) →
                    ∀ (I : J → Type) [∀ (j : J), Finite (I j)] (r : J → ℕ) (φ : (j : J) → I j → Fin (r j) → ℝ),
                      (∀ (j : J), r j + 1 = d) →
                        (∀ (j : J), NamelessShapes.Challenge.IsPolytope (φ j)) →
                          ∀ (F : (j : J) → ↑S → NamelessShapes.Challenge.Realization (φ j)),
                            (∀ (j : J) (i : I j) (a : Fin (r j)),
                                NamelessShapes.Challenge.IsRegular fun (y : ↑S) ↦ ↑(F j y) i a) →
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
                                                  ∀ (w : NamelessShapes.Challenge.Realization v) (j : J),
                                                    NamelessShapes.Challenge.IsMarkedFace
                                                      (↑(F j (Θ (NamelessShapes.Challenge.cls w)))) (↑w) (e j)
```

Uses: [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsRegular`](VERIFY.md#def-namelessshapes-challenge-isregular), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.ActsByBasicMaps`](VERIFY.md#def-namelessshapes-challenge-actsbybasicmaps), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.O`](VERIFY.md#def-namelessshapes-challenge-o), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.IsEquivariant`](VERIFY.md#def-namelessshapes-challenge-isequivariant), [`NamelessShapes.Challenge.IsMarkedFace`](VERIFY.md#def-namelessshapes-challenge-ismarkedface), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.IsReflection`](VERIFY.md#def-namelessshapes-challenge-isreflection), [`NamelessShapes.Challenge.IsBasic`](VERIFY.md#def-namelessshapes-challenge-isbasic), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls).

### File `NamelessShapes/RegularMapsWithoutNames.lean`

<a id="def-namelessshapes-regularmaps-isregularmap"></a>
**`NamelessShapes.RegularMaps.IsRegularMap`** (line 46). A map between two sets of points is regular: each coordinate is a regular function.

```lean
def NamelessShapes.RegularMaps.IsRegularMap : {ν μ : Type} → {S : Set (ν → ℝ)} → {T : Set (μ → ℝ)} → (↑S → ↑T) → Prop :=
fun {ν μ : Type} {S : Set (ν → ℝ)} {T : Set (μ → ℝ)} (f : ↑S → ↑T) ↦
  ∀ (k : μ), NamelessShapes.Challenge.IsRegular fun (y : ↑S) ↦ ↑(f y) k
```

Uses: [`NamelessShapes.Challenge.IsRegular`](VERIFY.md#def-namelessshapes-challenge-isregular).

<a id="def-namelessshapes-regularmaps-isregularbothways"></a>
**`NamelessShapes.RegularMaps.IsRegularBothWays`** (line 49). The homeomorphism `Θ` from the shape space with names to `S` is regular in both directions: the point `Θ [w]` is a regular function of the coordinates of the realization `w`, and some choice `W` of one realization in each class has coordinates that are regular functions on `S`.

```lean
def NamelessShapes.RegularMaps.IsRegularBothWays : {V ν : Type} →
  {d : ℕ} → {v : V → Fin d → ℝ} → {S : Set (ν → ℝ)} → NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑S → Prop :=
fun {V ν : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)} (Θ : NamelessShapes.Challenge.ShapeSpace v ≃ₜ ↑S) ↦
  (∀ (k : ν),
      ∃ (p : MvPolynomial (V × Fin d) ℚ) (q : MvPolynomial (V × Fin d) ℚ),
        ∀ (w : NamelessShapes.Challenge.Realization v),
          (MvPolynomial.aeval fun (a : V × Fin d) ↦ ↑w a.1 a.2) q ≠ 0 ∧
            ↑(Θ (NamelessShapes.Challenge.cls w)) k =
              (MvPolynomial.aeval fun (a : V × Fin d) ↦ ↑w a.1 a.2) p /
                (MvPolynomial.aeval fun (a : V × Fin d) ↦ ↑w a.1 a.2) q) ∧
    ∃ (W : ↑S → NamelessShapes.Challenge.Realization v),
      (∀ (y : ↑S), NamelessShapes.Challenge.cls (W y) = Θ.symm y) ∧
        ∀ (a : V) (k : Fin d), NamelessShapes.Challenge.IsRegular fun (y : ↑S) ↦ ↑(W y) a k
```

Uses: [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsRegular`](VERIFY.md#def-namelessshapes-challenge-isregular), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls).

<a id="def-namelessshapes-regularmaps-hasfaceshape"></a>
**`NamelessShapes.RegularMaps.HasFaceShape`** (line 55). The list `e` is a marked face of `w` with the shape of a realization of `Q`, and each realization of `Q` with this shape is in the class `c`.

```lean
def NamelessShapes.RegularMaps.HasFaceShape : {I V : Type} →
  {r d : ℕ} → (Q : I → Fin r → ℝ) → (V → Fin d → ℝ) → (I → V) → NamelessShapes.Challenge.ShapeSpace Q → Prop :=
fun {I V : Type} {r d : ℕ} (Q : I → Fin r → ℝ) (w : V → Fin d → ℝ) (e : I → V)
    (c : NamelessShapes.Challenge.ShapeSpace Q) ↦
  (∃ (F : NamelessShapes.Challenge.Realization Q), NamelessShapes.Challenge.IsMarkedFace (↑F) w e) ∧
    ∀ (F : NamelessShapes.Challenge.Realization Q),
      NamelessShapes.Challenge.IsMarkedFace (↑F) w e → NamelessShapes.Challenge.cls F = c
```

Uses: [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsMarkedFace`](VERIFY.md#def-namelessshapes-challenge-ismarkedface), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls).

<a id="def-namelessshapes-regularmaps-hasfaceshape-sub0"></a>
**`NamelessShapes.RegularMaps.HasFaceShape₀`** (line 59). The same for the classes without names.

```lean
def NamelessShapes.RegularMaps.HasFaceShape₀ : {I V : Type} →
  {r d : ℕ} → (Q : I → Fin r → ℝ) → (V → Fin d → ℝ) → (I → V) → NamelessShapes.Challenge.ShapeSpace₀ Q → Prop :=
fun {I V : Type} {r d : ℕ} (Q : I → Fin r → ℝ) (w : V → Fin d → ℝ) (e : I → V)
    (c : NamelessShapes.Challenge.ShapeSpace₀ Q) ↦
  (∃ (F : NamelessShapes.Challenge.Realization Q), NamelessShapes.Challenge.IsMarkedFace (↑F) w e) ∧
    ∀ (F : NamelessShapes.Challenge.Realization Q),
      NamelessShapes.Challenge.IsMarkedFace (↑F) w e → NamelessShapes.Challenge.cls₀ F = c
```

Uses: [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsMarkedFace`](VERIFY.md#def-namelessshapes-challenge-ismarkedface), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.cls₀`](VERIFY.md#def-namelessshapes-challenge-cls-sub0), [`NamelessShapes.Challenge.ShapeSpace₀`](VERIFY.md#def-namelessshapes-challenge-shapespace-sub0).

<a id="def-namelessshapes-regularmaps-everyregularmap"></a>
**`NamelessShapes.RegularMaps.EveryRegularMap`** (line 63). The statement for one dimension `d`.

```lean
def NamelessShapes.RegularMaps.EveryRegularMap : ℕ → Prop :=
fun (d : ℕ) ↦
  ∀ (ν μ : Type) [Finite ν] [Finite μ] (S : Set (ν → ℝ)) (T : Set (μ → ℝ)),
    NamelessShapes.Challenge.IsBasic S →
      S.Nonempty →
        NamelessShapes.Challenge.IsBasic T →
          T.Nonempty →
            ∀ (f : ↑S → ↑T),
              NamelessShapes.RegularMaps.IsRegularMap f →
                ∀ (N : ℕ),
                  ∃ (I : Type) (V : Type) (x : Fintype I) (x_1 : Fintype V) (r : ℕ) (Q : I → Fin r → ℝ) (P :
                    V → Fin d → ℝ) (e : I → V) (Θ : NamelessShapes.Challenge.ShapeSpace P ≃ₜ ↑S) (Ψ :
                    NamelessShapes.Challenge.ShapeSpace Q ≃ₜ ↑T) (Θ₀ : NamelessShapes.Challenge.ShapeSpace₀ P ≃ₜ ↑S) (Ψ₀
                    : NamelessShapes.Challenge.ShapeSpace₀ Q ≃ₜ ↑T),
                    (r + 1 = d ∧
                        NamelessShapes.Challenge.IsPolytope P ∧
                          NamelessShapes.Challenge.IsPolytope Q ∧ N < Fintype.card V ∧ N < Fintype.card I) ∧
                      (NamelessShapes.Challenge.Aut P = ⊥ ∧ NamelessShapes.Challenge.Aut Q = ⊥) ∧
                        NamelessShapes.Challenge.IsFacet P (Set.range e) ∧
                          (NamelessShapes.RegularMaps.IsRegularBothWays Θ ∧
                              NamelessShapes.RegularMaps.IsRegularBothWays Ψ) ∧
                            (∀ (w : NamelessShapes.Challenge.Realization P),
                                NamelessShapes.RegularMaps.HasFaceShape Q (↑w) e
                                  (Ψ.symm (f (Θ (NamelessShapes.Challenge.cls w))))) ∧
                              (∀ (w : NamelessShapes.Challenge.Realization P),
                                  Θ₀ (NamelessShapes.Challenge.cls₀ w) = Θ (NamelessShapes.Challenge.cls w)) ∧
                                (∀ (w : NamelessShapes.Challenge.Realization Q),
                                    Ψ₀ (NamelessShapes.Challenge.cls₀ w) = Ψ (NamelessShapes.Challenge.cls w)) ∧
                                  ∀ (w : NamelessShapes.Challenge.Realization P),
                                    NamelessShapes.RegularMaps.HasFaceShape₀ Q (↑w) e
                                      (Ψ₀.symm (f (Θ₀ (NamelessShapes.Challenge.cls₀ w))))
```

Uses: [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.IsFacet`](VERIFY.md#def-namelessshapes-challenge-isfacet), [`NamelessShapes.RegularMaps.HasFaceShape₀`](#def-namelessshapes-regularmaps-hasfaceshape-sub0), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.RegularMaps.IsRegularBothWays`](#def-namelessshapes-regularmaps-isregularbothways), [`NamelessShapes.Challenge.IsBasic`](VERIFY.md#def-namelessshapes-challenge-isbasic), [`NamelessShapes.Challenge.cls₀`](VERIFY.md#def-namelessshapes-challenge-cls-sub0), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls), [`NamelessShapes.Challenge.ShapeSpace₀`](VERIFY.md#def-namelessshapes-challenge-shapespace-sub0), [`NamelessShapes.RegularMaps.IsRegularMap`](#def-namelessshapes-regularmaps-isregularmap), [`NamelessShapes.RegularMaps.HasFaceShape`](#def-namelessshapes-regularmaps-hasfaceshape).

### File `NamelessShapes/RemarkTetrahedral.lean`

<a id="def-namelessshapes-remarks-projectivelyunique"></a>
**`NamelessShapes.Remarks.ProjectivelyUnique`** (line 41). `v` is projectively unique: each isomorphism from its face lattice to that of a polytope is induced by a projective map.

```lean
def NamelessShapes.Remarks.ProjectivelyUnique : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  ∀ (W : Type) [Fintype W] (w : W → Fin d → ℝ),
    NamelessShapes.Challenge.IsPolytope w →
      ∀ (σ : V ≃ W), NamelessShapes.Challenge.IsCombIso v w σ → NamelessShapes.Challenge.IsProjIso v w σ
```

Uses: [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope).

<a id="def-namelessshapes-remarks-q"></a>
**`NamelessShapes.Remarks.q`** (line 47). The vertices of a regular tetrahedron in `ℝ³`.

```lean
def NamelessShapes.Remarks.q : Fin 4 → Fin 3 → ℝ :=
![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]
```

<a id="def-namelessshapes-remarks-vtx"></a>
**`NamelessShapes.Remarks.vtx`** (line 49). The points `(q_i, 0)` of `ℝ³ × ℝ`.

```lean
def NamelessShapes.Remarks.vtx : Fin 4 → EuclideanSpace ℝ (Fin 4) :=
fun (i : Fin 4) ↦
  NamelessShapes.Challenge.point
    ![NamelessShapes.Remarks.q i 0, NamelessShapes.Remarks.q i 1, NamelessShapes.Remarks.q i 2, 0]
```

Uses: [`NamelessShapes.Remarks.q`](#def-namelessshapes-remarks-q), [`NamelessShapes.Challenge.point`](VERIFY.md#def-namelessshapes-challenge-point).

<a id="def-namelessshapes-remarks-axis"></a>
**`NamelessShapes.Remarks.axis`** (line 51). The vector `(0, 1)` of `ℝ³ × ℝ`.

```lean
def NamelessShapes.Remarks.axis : EuclideanSpace ℝ (Fin 4) :=
NamelessShapes.Challenge.point ![0, 0, 0, 1]
```

Uses: [`NamelessShapes.Challenge.point`](VERIFY.md#def-namelessshapes-challenge-point).

<a id="def-namelessshapes-remarks-tetrot"></a>
**`NamelessShapes.Remarks.tetRot`** (line 54). The rotations of the regular tetrahedron, acting on `ℝ³ × ℝ`: the linear isometries with determinant `1` that fix `(0, 1)` and map the set of the vertices `(q_i, 0)` onto itself.

```lean
def NamelessShapes.Remarks.tetRot : Subgroup (NamelessShapes.Challenge.O 4) :=
{
  carrier :=
    {g : NamelessShapes.Challenge.O 4 |
      ⇑g '' Set.range NamelessShapes.Remarks.vtx = Set.range NamelessShapes.Remarks.vtx ∧
        g NamelessShapes.Remarks.axis = NamelessShapes.Remarks.axis ∧ LinearMap.det ↑g.toLinearEquiv = 1},
  mul_mem' := @NamelessShapes.Remarks.tetRot._proof_1, one_mem' := NamelessShapes.Remarks.tetRot._proof_2,
  inv_mem' := @NamelessShapes.Remarks.tetRot._proof_3 }
```

Uses: [`NamelessShapes.Challenge.O`](VERIFY.md#def-namelessshapes-challenge-o), [`NamelessShapes.Remarks.vtx`](#def-namelessshapes-remarks-vtx), [`NamelessShapes.Remarks.axis`](#def-namelessshapes-remarks-axis).

<a id="def-namelessshapes-remarks-istetrahedral"></a>
**`NamelessShapes.Remarks.IsTetrahedral`** (line 215). The parts of the claim for one polytope `v`: it is a projectively unique `4`-polytope with one class with names; the `12` isometries of `tetRot` permute its vertices, and `s` is the isomorphism from `tetRot` to the group of its automorphisms that this gives; and they are the only affine maps that take the set of the vertices onto itself.

```lean
def NamelessShapes.Remarks.IsTetrahedral : {V : Type} → (V → Fin 4 → ℝ) → Prop :=
fun {V : Type} (v : V → Fin 4 → ℝ) ↦
  NamelessShapes.Challenge.IsPolytope v ∧
    NamelessShapes.Remarks.ProjectivelyUnique v ∧
      Nat.card (NamelessShapes.Challenge.ShapeSpace v) = 1 ∧
        (∃ (s : ↥NamelessShapes.Remarks.tetRot ≃* ↥(NamelessShapes.Challenge.Aut v)),
            ∀ (g : ↥NamelessShapes.Remarks.tetRot) (a : V),
              ↑g (NamelessShapes.Challenge.point (v a)) = NamelessShapes.Challenge.point (v (↑(s g) a))) ∧
          ∀ (T : EuclideanSpace ℝ (Fin 4) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 4)),
            ((⇑T '' Set.range fun (a : V) ↦ NamelessShapes.Challenge.point (v a)) =
                Set.range fun (a : V) ↦ NamelessShapes.Challenge.point (v a)) ↔
              ∃ (g : ↥NamelessShapes.Remarks.tetRot), ∀ (x : EuclideanSpace ℝ (Fin 4)), T x = ↑g x
```

Uses: [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Remarks.ProjectivelyUnique`](#def-namelessshapes-remarks-projectivelyunique), [`NamelessShapes.Challenge.O`](VERIFY.md#def-namelessshapes-challenge-o), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Remarks.tetRot`](#def-namelessshapes-remarks-tetrot), [`NamelessShapes.Challenge.point`](VERIFY.md#def-namelessshapes-challenge-point).

### File `NamelessShapes/ReversedLine.lean`

<a id="def-namelessshapes-reflections-isexchange"></a>
**`NamelessShapes.Reflections.IsExchange`** (line 1321). The two exceptional kinds of automorphisms, (i) and (ii) of Theorem 8.1.

```lean
def NamelessShapes.Reflections.IsExchange : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Equiv.Perm V → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (s : Equiv.Perm V) ↦
  (∃ (A : Set V),
      NamelessShapes.Challenge.IsFacet v A ∧
        NamelessShapes.Challenge.IsFacet v (⇑s '' A) ∧
          ⇑s '' A ≠ A ∧
            A ∪ ⇑s '' A = Set.univ ∧
              ∀ (Z : Set V), NamelessShapes.Challenge.IsFacet v Z → Z ≠ A → Z ≠ ⇑s '' A → ⇑s '' Z = Z) ∨
    ∃ (a : V),
      s a ≠ a ∧
        (∀ (Z : Set V), NamelessShapes.Challenge.IsFacet v Z → a ∈ Z ∨ s a ∈ Z) ∧ ∀ (b : V), b ≠ a → b ≠ s a → s b = b
```

Uses: [`NamelessShapes.Challenge.IsFacet`](VERIFY.md#def-namelessshapes-challenge-isfacet).

### File `NamelessShapes/ReversedLinesFixedShapes.lean`

<a id="def-namelessshapes-reflections-fixedshapes"></a>
**`NamelessShapes.Reflections.FixedShapes`** (line 50). `M(P)^s`: the classes with names that the permutation `s` fixes.

```lean
def NamelessShapes.Reflections.FixedShapes : {V : Type} →
  {d : ℕ} → (v : V → Fin d → ℝ) → Equiv.Perm V → Set (NamelessShapes.Challenge.ShapeSpace v) :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (s : Equiv.Perm V) ↦
  {c : NamelessShapes.Challenge.ShapeSpace v |
    ∀ (x x' : NamelessShapes.Challenge.Realization v),
      NamelessShapes.Challenge.cls x = c →
        NamelessShapes.Challenge.IsRenamed s x x' → NamelessShapes.Challenge.cls x' = c}
```

Uses: [`NamelessShapes.Challenge.ShapeSpace`](VERIFY.md#def-namelessshapes-challenge-shapespace), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsRenamed`](VERIFY.md#def-namelessshapes-challenge-isrenamed), [`NamelessShapes.Challenge.cls`](VERIFY.md#def-namelessshapes-challenge-cls).

### File `NamelessShapes/SameCuts.lean`

<a id="def-namelessshapes-samecuts-rationalcuts"></a>
**`NamelessShapes.SameCuts.RationalCuts`** (line 62). The numbers of the cuts are rational: `κ` is rational, all entries of the vectors `a^r_l` are rational, and the entries `a^r_{l,H}`, `H ⊃ l`, are positive.

```lean
def NamelessShapes.SameCuts.RationalCuts : {m n : ℕ} →
  {G V : Type} →
    [inst : Group G] →
      [inst_1 : MulAction G V] →
        {S : Set (Fin n → ℝ)} → {X : ↑S → V → Fin (m + 1) → ℝ} → {V0 : Set V} → PL.N2.CutData G X V0 → Prop :=
fun {m n : ℕ} {G V : Type} [Group G] [MulAction G V] {S : Set (Fin n → ℝ)} {X : ↑S → V → Fin (m + 1) → ℝ} {V0 : Set V}
    (D : PL.N2.CutData G X V0) ↦
  (∃ (x : ℚ), D.κ = ↑x) ∧
    (∀ (p : V × V) (r : PL.N2.Idx n (PL.N2.turn G p)) (Z : Set V), ∃ (x : ℚ), D.a p r Z = ↑x) ∧
      ∀ (v w : V),
        PL.N2.Eg X V0 v w →
          ∀ (r : PL.N2.Idx n (PL.N2.turn G (D.rep s(v, w)))) (Z : Set V),
            PL.N2.Fc X Z → (D.rep s(v, w)).1 ∈ Z → (D.rep s(v, w)).2 ∈ Z → 0 < D.a (D.rep s(v, w)) r Z
```

Uses: [`PL.N2.CutData`](#def-pl-n2-cutdata), [`PL.N2.Fc`](#def-pl-n2-fc), [`PL.N2.Eg`](#def-pl-n2-eg), [`PL.N2.Idx`](#def-pl-n2-idx), [`PL.N2.turn`](#def-pl-n2-turn).

<a id="def-namelessshapes-samecuts-regularcoefficients"></a>
**`NamelessShapes.SameCuts.RegularCoefficients`** (line 408). The coefficients of the form `φ y` are regular functions of `y`: the coefficient of the first coordinate of `ℝ × ℝ^d` and those of the coordinates `x_k` of `ℝ^d`.

```lean
def NamelessShapes.SameCuts.RegularCoefficients : {m n : ℕ} →
  {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} → (↑(PT4.Ari.Basic E0 H0) → Module.Dual ℝ (PT4Fin.Eh (m + 1))) → Prop :=
fun {m n : ℕ} {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)}
    (φ : ↑(PT4.Ari.Basic E0 H0) → Module.Dual ℝ (PT4Fin.Eh (m + 1))) ↦
  (PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ (φ y) (1, 0)) ∧
    ∀ (k : Fin (m + 1)), PT4.Fp.Reg E0 H0 fun (y : ↑(PT4.Ari.Basic E0 H0)) ↦ (φ y) (0, Pi.single k 1)
```

Uses: [`PT4.Ari.Basic`](#def-pt4-ari-basic), [`PT4.Fp.Reg`](#def-pt4-fp-reg), [`PT4Fin.Eh`](#def-pt4fin-eh).

### File `NamelessShapes/ShortProofs/WeakSystems.lean`

<a id="def-short4-a-dg"></a>
**`Short4.A.dg`** (line 42). The signs q_1, .., q_k, then their product, then 1.

```lean
def Short4.A.dg : (k n : ℕ) → (Fin k → ℤˣ) →* Fin n → ℤˣ :=
fun (k n : ℕ) ↦
  {
    toFun := fun (u : Fin k → ℤˣ) (i : Fin n) ↦
      if h : ↑i < k then u ⟨↑i, h⟩ else if ↑i = k then ∏ j : Fin k, u j else 1,
    map_one' := Short4.A.dg._proof_1 k n, map_mul' := Short4.A.dg._proof_2 k n }
```

### File `NamelessShapes/SmallClaims.lean`

<a id="def-namelessshapes-remarks-onleg"></a>
**`NamelessShapes.Remarks.onLeg`** (line 116). The point with the parameter `t` on the leg `k`.

```lean
def NamelessShapes.Remarks.onLeg : {m : ℕ} → Fin m → ↑(Set.Ico 0 1) → NamelessShapes.Challenge.Star m :=
fun {m : ℕ} (k : Fin m) (t : ↑(Set.Ico 0 1)) ↦
  Quot.mk (fun (p q : Fin m × ↑(Set.Ico 0 1)) ↦ p = q ∨ ↑p.2 = 0 ∧ ↑q.2 = 0) (k, t)
```

Uses: [`NamelessShapes.Challenge.Star`](VERIFY.md#def-namelessshapes-challenge-star).

<a id="def-namelessshapes-remarks-tip"></a>
**`NamelessShapes.Remarks.tip`** (line 171). The ends of the letter `Y`: `(0, -1)`, `(1, 1)` and `(-1, 1)`.

```lean
def NamelessShapes.Remarks.tip : Fin 3 → ℝ × ℝ :=
![(0, -1), (1, 1), (-1, 1)]
```

<a id="def-namelessshapes-remarks-lettery"></a>
**`NamelessShapes.Remarks.letterY`** (line 174). An open letter `Y` in the plane: the segments from `0` to the three tips, without the tips.

```lean
def NamelessShapes.Remarks.letterY : Set (ℝ × ℝ) :=
{p : ℝ × ℝ | ∃ (k : Fin 3) (t : ↑(Set.Ico 0 1)), p = ↑t • NamelessShapes.Remarks.tip k}
```

Uses: [`NamelessShapes.Remarks.tip`](#def-namelessshapes-remarks-tip).

### File `NamelessShapes/StepsForTheHosts.lean`

<a id="def-namelessshapes-remarks-sectionfourtwo"></a>
**`NamelessShapes.Remarks.SectionFourTwo`** (line 51). What Section 4.2 proves about the polytope `P` with its large hosts `L`: the equation (4.1), its converse, the Steps 4.a to 4.e, and the conclusion.

```lean
structure NamelessShapes.Remarks.SectionFourTwo {r : ℕ} {G : Type} [Group G] {H : PL.N2.Ex.Host r} {W : Type}
  {P : W → Fin (r + 4) → ℝ} {b : ℕ} (L : PL.N2.Ex.Large H G W P b) : Prop
number of parameters: 8
fields:
  NamelessShapes.Remarks.SectionFourTwo.own : ∀ (F : Set W),
      PT4Fin.IsFacet P F →
        ∀ (g : G) (u : H.U),
          H.sideU u ∨ H.cubeU u → L.lg (g, u) ∈ F → (∃ q ∈ H.Ex, F = L.Fq g q) ∧ ∀ w ∈ F, ∃ (u' : H.U), w = L.lg (g, u')
  NamelessShapes.Remarks.SectionFourTwo.conv : ∀ (g : G),
      ∀ q ∈ H.Ex, (∃ (u : H.U), (H.sideU u ∨ H.cubeU u) ∧ H.fn u q = 0) → PT4Fin.IsFacet P (L.Fq g q)
  NamelessShapes.Remarks.SectionFourTwo.full : ∀ (g : G) (x : Fin H.nA) (z : Fin H.nB) (J : Finset (Fin r)),
      H.valid x z J → PT4Fin.IsFacet P (L.Fq g (H.pt x z J))
  NamelessShapes.Remarks.SectionFourTwo.kinds : ∀ (α : Equiv.Perm W),
      PU6.IsCombIso P P α →
        ⇑α '' {w : W | L.Cube w} = {w : W | L.Cube w} ∧ ⇑α '' {w : W | L.Side w} = {w : W | L.Side w}
  NamelessShapes.Remarks.SectionFourTwo.cycles : ∀ (α : Equiv.Perm W),
      PU6.IsCombIso P P α → ∃ (g : G), L.Keeps ((L.act g)⁻¹ * α)
  NamelessShapes.Remarks.SectionFourTwo.sides : ∀ (α' : Equiv.Perm W),
      PU6.IsCombIso P P α' →
        L.Keeps α' →
          (∀ (i : Fin H.nA), α' (L.lg (1, PL.N2.Ex.Host.U.a i)) = L.lg (1, PL.N2.Ex.Host.U.a i)) ∧
            ∀ (j : Fin H.nB), α' (L.lg (1, PL.N2.Ex.Host.U.b j)) = L.lg (1, PL.N2.Ex.Host.U.b j)
  NamelessShapes.Remarks.SectionFourTwo.cube : ∀ (α' : Equiv.Perm W),
      PU6.IsCombIso P P α' →
        L.Keeps α' → ∀ (i : Fin r) (t : Bool), α' (L.lg (1, PL.N2.Ex.Host.U.c i t)) = L.lg (1, PL.N2.Ex.Host.U.c i t)
  NamelessShapes.Remarks.SectionFourTwo.flag : ∀ (α' : Equiv.Perm W), PU6.IsCombIso P P α' → L.Keeps α' → α' = 1
  NamelessShapes.Remarks.SectionFourTwo.exact : ∀ (α : Equiv.Perm W), PU6.IsCombIso P P α ↔ ∃ (g : G), α = L.act g
constructor:
  NamelessShapes.Remarks.SectionFourTwo.mk {r : ℕ} {G : Type} [Group G] {H : PL.N2.Ex.Host r} {W : Type}
    {P : W → Fin (r + 4) → ℝ} {b : ℕ} {L : PL.N2.Ex.Large H G W P b}
    (own :
      ∀ (F : Set W),
        PT4Fin.IsFacet P F →
          ∀ (g : G) (u : H.U),
            H.sideU u ∨ H.cubeU u →
              L.lg (g, u) ∈ F → (∃ q ∈ H.Ex, F = L.Fq g q) ∧ ∀ w ∈ F, ∃ (u' : H.U), w = L.lg (g, u'))
    (conv : ∀ (g : G), ∀ q ∈ H.Ex, (∃ (u : H.U), (H.sideU u ∨ H.cubeU u) ∧ H.fn u q = 0) → PT4Fin.IsFacet P (L.Fq g q))
    (full :
      ∀ (g : G) (x : Fin H.nA) (z : Fin H.nB) (J : Finset (Fin r)),
        H.valid x z J → PT4Fin.IsFacet P (L.Fq g (H.pt x z J)))
    (kinds :
      ∀ (α : Equiv.Perm W),
        PU6.IsCombIso P P α →
          ⇑α '' {w : W | L.Cube w} = {w : W | L.Cube w} ∧ ⇑α '' {w : W | L.Side w} = {w : W | L.Side w})
    (cycles : ∀ (α : Equiv.Perm W), PU6.IsCombIso P P α → ∃ (g : G), L.Keeps ((L.act g)⁻¹ * α))
    (sides :
      ∀ (α' : Equiv.Perm W),
        PU6.IsCombIso P P α' →
          L.Keeps α' →
            (∀ (i : Fin H.nA), α' (L.lg (1, PL.N2.Ex.Host.U.a i)) = L.lg (1, PL.N2.Ex.Host.U.a i)) ∧
              ∀ (j : Fin H.nB), α' (L.lg (1, PL.N2.Ex.Host.U.b j)) = L.lg (1, PL.N2.Ex.Host.U.b j))
    (cube :
      ∀ (α' : Equiv.Perm W),
        PU6.IsCombIso P P α' →
          L.Keeps α' → ∀ (i : Fin r) (t : Bool), α' (L.lg (1, PL.N2.Ex.Host.U.c i t)) = L.lg (1, PL.N2.Ex.Host.U.c i t))
    (flag : ∀ (α' : Equiv.Perm W), PU6.IsCombIso P P α' → L.Keeps α' → α' = 1)
    (exact : ∀ (α : Equiv.Perm W), PU6.IsCombIso P P α ↔ ∃ (g : G), α = L.act g) :
    NamelessShapes.Remarks.SectionFourTwo L
```

Uses: [`PL.N2.Ex.Host.nA`](#def-pl-n2-ex-host-na), [`PL.N2.Ex.Host.U`](#def-pl-n2-ex-host-u), [`PT4Fin.IsFacet`](#def-pt4fin-isfacet), [`PL.N2.Ex.Host.cubeU`](#def-pl-n2-ex-host-cubeu), [`PL.N2.Ex.Large`](#def-pl-n2-ex-large), [`PL.N2.Ex.Large.Side`](#def-pl-n2-ex-large-side), [`PU6.IsCombIso`](#def-pu6-iscombiso), [`PL.N2.Ex.Host.Ex`](#def-pl-n2-ex-host-ex), [`PL.N2.Ex.Large.Cube`](#def-pl-n2-ex-large-cube), [`PL.N2.Ex.Host.sideU`](#def-pl-n2-ex-host-sideu), [`PL.N2.Ex.Host.fn`](#def-pl-n2-ex-host-fn), [`PL.N2.Ex.Host.pt`](#def-pl-n2-ex-host-pt), [`PL.N2.Ex.Host`](#def-pl-n2-ex-host), [`PL.N2.Ex.Large.Keeps`](#def-pl-n2-ex-large-keeps), [`PL.N2.Ex.Host.valid`](#def-pl-n2-ex-host-valid), [`PL.N2.Ex.Pt`](#def-pl-n2-ex-pt), [`PL.N2.Ex.Host.nB`](#def-pl-n2-ex-host-nb), [`PL.N2.Ex.Large.Fq`](#def-pl-n2-ex-large-fq).

<a id="def-namelessshapes-remarks-kk"></a>
**`NamelessShapes.Remarks.KK`** (line 122). `K_y = X_y ∩ {all E^r_l[y] ≥ 0} ∩ {all h_v[y] ≥ 0}`.

```lean
def NamelessShapes.Remarks.KK : {m n : ℕ} →
  {G V : Type} →
    [inst : Group G] →
      [inst_1 : MulAction G V] →
        [Fintype V] →
          {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} →
            [MulAction G ↑(PT4.Ari.Basic E0 H0)] →
              {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ} →
                {V0 : Set V} →
                  (G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)) →
                    PL.N2.CutData G X V0 → ℕ → ↑(PT4.Ari.Basic E0 H0) → Set (Fin (m + 1) → ℝ) :=
fun {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)}
    [MulAction G ↑(PT4.Ari.Basic E0 H0)] {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ} {V0 : Set V}
    (ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)) (D : PL.N2.CutData G X V0) (ω : ℕ)
    (y : ↑(PT4.Ari.Basic E0 H0)) ↦
  {x : Fin (m + 1) → ℝ |
    x ∈ (convexHull ℝ) (Set.range (X y)) ∧
      (∀ (v w : V),
          PL.N2.Eg X V0 v w → ∀ (r : PL.N2.Idx n (PL.N2.turn G (D.rep s(v, w)))), 0 ≤ (D.Ec ρ s(v, w) r y) (1, x)) ∧
        ∀ v ∈ V0, 0 ≤ (PL.N2.hv D ω v y) (1, x)}
```

Uses: [`PT4.Ari.Basic`](#def-pt4-ari-basic), [`PL.N2.CutData`](#def-pl-n2-cutdata), [`PL.N2.CutData.Ec`](#def-pl-n2-cutdata-ec), [`PL.N2.Eg`](#def-pl-n2-eg), [`PL.N2.Idx`](#def-pl-n2-idx), [`PL.N2.turn`](#def-pl-n2-turn), [`PT4Fin.Eh`](#def-pt4fin-eh), [`PL.N2.hv`](#def-pl-n2-hv).

<a id="def-namelessshapes-remarks-uu"></a>
**`NamelessShapes.Remarks.UU`** (line 126). `U_v[y] = {h_v[y] ≤ 0, p ≥ 0 for all p in I_v}`.

```lean
def NamelessShapes.Remarks.UU : {m n : ℕ} →
  {G V : Type} →
    [inst : Group G] →
      [inst_1 : MulAction G V] →
        [Fintype V] →
          {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} →
            [MulAction G ↑(PT4.Ari.Basic E0 H0)] →
              {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ} →
                {V0 : Set V} →
                  (G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)) →
                    PL.N2.CutData G X V0 → ℕ → V → ↑(PT4.Ari.Basic E0 H0) → Set (Fin (m + 1) → ℝ) :=
fun {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)}
    [MulAction G ↑(PT4.Ari.Basic E0 H0)] {X : ↑(PT4.Ari.Basic E0 H0) → V → Fin (m + 1) → ℝ} {V0 : Set V}
    (ρ : G →* ↥(Matrix.orthogonalGroup (Fin (m + 1)) ℝ)) (D : PL.N2.CutData G X V0) (ω : ℕ) (v : V)
    (y : ↑(PT4.Ari.Basic E0 H0)) ↦
  {x : Fin (m + 1) → ℝ | (PL.N2.hv D ω v y) (1, x) ≤ 0 ∧ ∀ p ∈ PL.N2.IN D v, 0 ≤ (PL.N2.fm ρ D p y) (1, x)}
```

Uses: [`PT4.Ari.Basic`](#def-pt4-ari-basic), [`PL.N2.fm`](#def-pl-n2-fm), [`PL.N2.CutData`](#def-pl-n2-cutdata), [`PL.N2.IN`](#def-pl-n2-in), [`PT4Fin.Eh`](#def-pt4fin-eh), [`PL.N2.hv`](#def-pl-n2-hv), [`PL.N2.FN`](#def-pl-n2-fn).

### File `NamelessShapes/StrongGoodStars.lean`

<a id="def-namelessshapes-stronggoodstars-serves"></a>
**`NamelessShapes.StrongGoodStars.Serves`** (line 41). The number `ε` serves for the star `(h0; p0)` in the sense of Appendix A of the companion paper: each regular family of stars with coefficients that differ from those of `(h0; p0)` by less than `ε` has, with numbers `f ≥ 1`, `k` and `N0`, for every `N ≥ N0` hosts with more than `N` vertices and with a large layout with the numbers `(N, k, f)`.

```lean
def NamelessShapes.StrongGoodStars.Serves : (r : ℕ) →
  {I : Type} → ℝ → (Fin (r + 3 + 2) → ℝ) → (I → Fin (r + 3 + 2) → ℝ) → Prop :=
fun (r : ℕ) {I : Type} (ε : ℝ) (h0 : Fin (r + 3 + 2) → ℝ) (p0 : I → Fin (r + 3 + 2) → ℝ) ↦
  ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)),
    MarkedFacets.LargeLayouts.Notions.IsBasic S →
      S.Nonempty →
        ∀ (h : ↑S → Fin (r + 3 + 2) → ℝ) (p : ↑S → I → Fin (r + 3 + 2) → ℝ),
          MarkedFacets.LargeLayouts.IsNearFamily (r + 3) ε h0 p0 h p →
            ∃ (f : ℕ) (k : ℕ) (N0 : ℕ),
              1 ≤ f ∧
                ∀ (N : ℕ),
                  N0 ≤ N →
                    ∃ (U : Type) (K : Type) (x : Fintype U) (x_1 : Fintype K) (x_2 : ↑S → U → Fin (r + 4 + 1) → ℝ) (q :
                      ↑S → K → Fin (r + 4 + 1) → ℝ) (Z : Option I ⊕ K → U → Prop),
                      MarkedFacets.LargeLayouts.IsHostFamily (r + 4) h p x_2 q Z ∧
                        N < Fintype.card U ∧
                          ∃ (a : Fin (N + 101 + f) → U) (b : Fin (N + 101) → U) (s : Fin r → U) (s' : Fin r → U),
                            MarkedFacets.LargeLayouts.IsLargeLayout
                              (fun (φ : Option I ⊕ K) ↦ ∃ (o : Option I), φ = Sum.inl o) Z N k f a b s s'
```

Uses: [`MarkedFacets.LargeLayouts.IsHostFamily`](#def-markedfacets-largelayouts-ishostfamily), [`MarkedFacets.LargeLayouts.IsLargeLayout`](#def-markedfacets-largelayouts-islargelayout), [`MarkedFacets.LargeLayouts.Notions.IsBasic`](#def-markedfacets-largelayouts-notions-isbasic), [`MarkedFacets.LargeLayouts.IsNearFamily`](#def-markedfacets-largelayouts-isnearfamily).

### File `NamelessShapes/SymmetryLociAll.lean`

<a id="def-namelessshapes-reflections-symmetricclasses"></a>
**`NamelessShapes.Reflections.symmetricClasses`** (line 145). The classes without names that contain a realization with a projective symmetry other than the identity.

```lean
def NamelessShapes.Reflections.symmetricClasses : {V : Type} →
  {d : ℕ} → (v : V → Fin d → ℝ) → Set (NamelessShapes.Challenge.ShapeSpace₀ v) :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  {c : NamelessShapes.Challenge.ShapeSpace₀ v |
    ∃ (w : NamelessShapes.Challenge.Realization v),
      NamelessShapes.Challenge.cls₀ w = c ∧
        ∃ σ ∈ NamelessShapes.Challenge.Aut v, σ ≠ 1 ∧ NamelessShapes.Challenge.IsProjIso (↑w) (↑w) σ}
```

Uses: [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.Aut`](VERIFY.md#def-namelessshapes-challenge-aut), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.cls₀`](VERIFY.md#def-namelessshapes-challenge-cls-sub0), [`NamelessShapes.Challenge.ShapeSpace₀`](VERIFY.md#def-namelessshapes-challenge-shapespace-sub0).

<a id="def-namelessshapes-reflections-planecircle"></a>
**`NamelessShapes.Reflections.planeCircle`** (line 165). The circle in the plane.

```lean
def NamelessShapes.Reflections.planeCircle : Set (Fin 2 → ℝ) :=
{x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 = 1}
```

### File `NamelessShapes/TheoremAWithoutHypothesis.lean`

<a id="def-namelessshapes-triangulation-theorem-a-full"></a>
**`NamelessShapes.Triangulation.Theorem_A_full`** (line 126). **Theorem A** without a hypothesis.

```lean
def NamelessShapes.Triangulation.Theorem_A_full : Prop :=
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
                N < Fintype.card V ∧
                  NamelessShapes.Challenge.IsPolytope v ∧ Nonempty (NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ ↑X)) ∧
  (∀ (n : ℕ) (ι : Type) [inst : Fintype ι] (K L : Set (Finset ι)),
      NamelessShapes.Challenge.IsComplex K →
        NamelessShapes.Challenge.IsComplex L →
          L ⊆ K →
            (∀ F ∈ K, F.card ≤ n + 1) →
              NamelessShapes.Challenge.space K ≠ NamelessShapes.Challenge.space L →
                ∀ (d : ℕ),
                  max 4 (n + 1) ≤ d →
                    ∀ (N : ℕ),
                      ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ),
                        N < Fintype.card V ∧
                          NamelessShapes.Challenge.IsPolytope v ∧
                            Nonempty
                              (NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ
                                ↑(NamelessShapes.Challenge.space K \ NamelessShapes.Challenge.space L))) ∧
    (∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ),
        NamelessShapes.Challenge.IsPolytope v →
          LocallyCompactSpace (NamelessShapes.Challenge.ShapeSpace₀ v) ∧
            ∃ (κ : Type) (_ : Finite κ) (T : Set (κ → ℝ)),
              NamelessShapes.Challenge.IsSemialgebraic T ∧
                Bornology.IsBounded T ∧
                  (∃ (U : Set (κ → ℝ)), IsOpen U ∧ T = closure T ∩ U) ∧
                    Nonempty (NamelessShapes.Challenge.ShapeSpace₀ v ≃ₜ ↑T)) ∧
      ∀ (X : Type) [inst : TopologicalSpace X] [Nonempty X],
        (∃ (d : ℕ) (V : Type) (x : Fintype V) (v : V → Fin d → ℝ),
            NamelessShapes.Challenge.IsPolytope v ∧ Nonempty (X ≃ₜ NamelessShapes.Challenge.ShapeSpace₀ v)) ↔
          ∃ (ι : Type) (x : Fintype ι) (K : Set (Finset ι)) (L : Set (Finset ι)),
            NamelessShapes.Challenge.IsComplex K ∧
              NamelessShapes.Challenge.IsComplex L ∧
                L ⊆ K ∧ Nonempty (X ≃ₜ ↑(NamelessShapes.Challenge.space K \ NamelessShapes.Challenge.space L))
```

Uses: [`NamelessShapes.Challenge.IsComplex`](VERIFY.md#def-namelessshapes-challenge-iscomplex), [`NamelessShapes.Challenge.IsSemialgebraic`](VERIFY.md#def-namelessshapes-challenge-issemialgebraic), [`NamelessShapes.Challenge.IsProjIso`](VERIFY.md#def-namelessshapes-challenge-isprojiso), [`NamelessShapes.Challenge.IsCombIso`](VERIFY.md#def-namelessshapes-challenge-iscombiso), [`NamelessShapes.Challenge.space`](VERIFY.md#def-namelessshapes-challenge-space), [`NamelessShapes.Challenge.Realization`](VERIFY.md#def-namelessshapes-challenge-realization), [`NamelessShapes.Challenge.IsPolytope`](VERIFY.md#def-namelessshapes-challenge-ispolytope), [`NamelessShapes.Challenge.ShapeSpace₀`](VERIFY.md#def-namelessshapes-challenge-shapespace-sub0).

### File `NamelessShapes/Triangulation.lean`

<a id="def-namelessshapes-triangulation-theorem-6-1"></a>
**`NamelessShapes.Triangulation.Theorem_6_1`** (line 173). **Theorem 6.1**, as a proposition.

```lean
def NamelessShapes.Triangulation.Theorem_6_1 : Prop :=
∀ (m : ℕ) (B : Set (Fin m → ℝ)),
  Bornology.IsBounded B →
    NamelessShapes.Challenge.IsRealSemialgebraic B →
      ∃ (ι : Type) (x : Fintype ι) (K : Set (Finset ι)) (τ : ↑(NamelessShapes.Challenge.space K) ≃ₜ ↑(closure B)),
        NamelessShapes.Challenge.IsComplex K ∧
          ∀ F ∈ K,
            (∀ (x_1 : ↑(NamelessShapes.Challenge.space K)), (∀ (i : ι), i ∈ F ↔ ↑x_1 i ≠ 0) → ↑(τ x_1) ∈ B) ∨
              ∀ (x_1 : ↑(NamelessShapes.Challenge.space K)), (∀ (i : ι), i ∈ F ↔ ↑x_1 i ≠ 0) → ↑(τ x_1) ∉ B
```

Uses: [`NamelessShapes.Challenge.IsComplex`](VERIFY.md#def-namelessshapes-challenge-iscomplex), [`NamelessShapes.Challenge.space`](VERIFY.md#def-namelessshapes-challenge-space), [`NamelessShapes.Challenge.IsRealSemialgebraic`](#def-namelessshapes-challenge-isrealsemialgebraic).
