/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyDim.Hosts
public import Library.Restrict.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

(A1), "if": `JointIf`. (A2), "only if": `JointOnlyIf`. (C): `ArcPairs`. The list: R1 `TableLemma`, R2 `CornerTable`, R3 `Layers`, R4 `Interleave` and `Midpoints`, R5 `Stability` and `StabilityC`, R6 `ExplForms`, R7 `SmallFun`, R8 `Trunc`, R9 `GoodTables`, R10 `GlueThm`, R11 `Finiteness -> Approx`, R12 `SmallSteps` (from `Retract` and `Approx`), R13 `JointOnlyIf`, R14 `ArcPairs`. Not on the list: `ModelEx` (Section 2, explicit functions become regular on a model) and `LayerThm` (Lemma 15, the assembly of R3 to R7, R11, R12). PROVED HERE.

The joint position of two marked 2-faces, the statements.
Lemma 15 gives a model S' of S and the family X_y; R8 gives X'_y with the marked vertices g_i, h_j and simple other vertices; R10 gives the polytopes J_y and the homeomorphism of the classes with S'. The faces F_1, F_2 and their edges are intersections of facets of X'_y without a vertex in V_0, so they are faces of J_y with the same names; their rank is 3, because the frame T takes them to the g_i and to the h_j. In a realization in the class of y the linear bijection of R10 takes the marked vertices to positive multiples of g_i(y), h_j(y). At the end the class space is taken from S' to S by the model.

Notes on the statements. EVERY REALIZATION: `PT4.G.Cls` is the space of all realizations of the face lattice up to linear bijections and positive factors, names kept, with the quotient topology. A pair, its cyclic order (`Cyc`), the joint class (`JointAs`: one linear bijection of R^5; on V_1 + V_2 it is the bijection of the text, and each bijection of V_1 + V_2 extends to R^5). The frame map: `IsFrame` lists the conditions on l_1, l_2, c_1, c_2, B_1, B_2 (B_i is extended by 0 to c_1, c_2); the sign of the 5 x 5 determinant is the orientation of the text. `NullFrame`: one continuous choice for which the map is homotopic to a constant. The text says: to a constant on each component; a basic set has finitely many components, each open, and SO(3) is path connected, so this is the same.

=== STATEMENTS
* QPJ, LSJ, TopFam, GlueOut : Definitions of the words of the theorem: `Cyc` (a marked 2-face), `JointAs`, `IsPair`, `Realized`, `HalfFrame`, `IsFrame`, `NullFrame`, `JointOnlyIf`, and the words of the glue (`QPJ`, `LSJ`, `TopFam`, `GlueOut`, `GlueThm`).
-/

/-! # Two polygons joint: defs

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jc

open PT4.Dm PT4.Fp

open PT4Fin (Eh hom)

open PT4.Dm.Ct (hz)

open PT4.Fdm (TabR FGoodStarR FamHostR)

open PT4.Fa (RQ)

variable {s : Type}

/-! ## 2. The frame map -/
abbrev SO3 : Type := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-! ## 3. R1, R2: the table lemma and the corner -/
/-- R1 (Lemma 1): vectors x and forms N with the table of the facets of a d-polytope, x of rank d + 1, are the vertices and the facet forms of a polytope with the same face lattice -/
def TableLemma : Prop := ∀ (d : ℕ) (V : Type) [Fintype V] (v : V → Fin d → ℝ), PU6.IsPolytope v → ∀ (F : Type) [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] (x : V → F) (N : PT4.GConv.Fac v → Dual ℝ F),
  finrank ℝ (Submodule.span ℝ (Set.range x)) = d + 1 → (∀ Z i, 0 ≤ N Z (x i) ∧ (N Z (x i) = 0 ↔ i ∈ Z.1)) →
  ∃ (w : V → Fin d → ℝ) (Ψ : Eh d →ₗ[ℝ] F) (c : V → ℝ), PU6.IsPolytope w ∧ PU6.IsCombIso v w (Equiv.refl V) ∧ Function.Injective Ψ ∧ (∀ i, 0 < c i ∧ Ψ (hom w i) = c i • x i) ∧
    (∀ Z : Set V, PT4Fin.IsFacet w Z ↔ ∃ f, Z = {i | N f (x i) = 0}) ∧ ∀ y ∈ Submodule.span ℝ (Set.range x), (∀ f, 0 ≤ N f y) → ∃ b : V → ℝ, (∀ i, 0 ≤ b i) ∧ y = ∑ i, b i • x i

/-! ## 4. R9: good tables -/
/-- the names of the forms at a corner of dimension D + 1: at the axis ax a (the edge number a) the D other forms -/
structure QPJ {D : ℕ} {J : Type} (ax : J → Fin (D + 1)) (q : J → Fin D → Fin (D + 1)) : Prop where
  axi : Function.Injective ax
  inj : ∀ a, Function.Injective (q a)
  ne : ∀ a i, q a i ≠ ax a

variable {μ : Type}

/-- the forms of the limit star sigma_v(a) of a corner: t_m, and sum_i a^r_i t_(q i) - 1 for each edge number a in J and each row r -/
noncomputable def LSJ {D : ℕ} {J : Type} (q : J → Fin D → Fin (D + 1)) (τ : J → (Fin 3 ⊕ μ) → Fin D → ℝ) : Fin (D + 1) ⊕ J × (Fin 3 ⊕ μ) → EV (D + 2)
  | .inl m => Pi.single m.castSucc 1
  | .inr (a, r) => ∑ i, τ a r i • (Pi.single (q a i).castSucc 1 : EV (D + 2)) - Pi.single (Fin.last (D + 1)) 1

/-- R9 (Lemma 19), for the space R^(D+2); D = 3 in the text. L the edges, J v the edges at v with their axes; near each corner table α0 there is one rational table for which the stars of ALL corners are good -/
def GoodTables (D : ℕ) : Prop := ∀ (μ G L : Type) [Fintype μ] [Finite G] [Finite L] (J : G → Type) [∀ v, Fintype (J v)] (ax : ∀ v, J v → Fin (D + 1)) (q : ∀ v, J v → Fin D → Fin (D + 1)) (ed : ∀ v, J v → L),
  (∀ v, QPJ (ax v) (q v)) → (∀ v, Function.Injective (ed v)) → ∀ (δ : ℝ) (α0 : L → (Fin 3 ⊕ μ) → Fin D → ℝ), (∀ᶠ T in 𝓝 α0, ∀ l, TabR δ (T l)) → ∀ W ∈ 𝓝 α0,
    ∃ T ∈ W, (∀ l r i, T l r i ∈ RQ) ∧ (∀ v, Star (hz D) (LSJ (q v) fun a => T (ed v a))) ∧ ∀ v, FGoodStarR (hz D) (LSJ (q v) fun a => T (ed v a))

/-! ## 5. R10: the glue -/
/-- the edge graph of the vertices in G, read from the table -/
def Edg {A G Φ : Type} (Z : Φ → A ⊕ G → Prop) (g g' : G) : Prop := g ≠ g' ∧ ∀ u, (∀ f, Z f (.inr g) → Z f (.inr g') → Z f u) → u = .inr g ∨ u = .inr g'

/-- a family over S of (D+1)-polytopes with one table: x the vertices, l the facet forms; G is the set V_0 with (P1), (P2), (P3), A the other vertices -/
structure TopFam {D : ℕ} (E H : Finset (MvPolynomial s ℚ)) {A G Φ : Type} [Fintype A] [Fintype G] [Fintype Φ] (x : Basic E H → A ⊕ G → EV (D + 2)) (l : Basic E H → Φ → EV (D + 2)) (Z : Φ → A ⊕ G → Prop) : Prop where
  pol : ∀ y, Pol (x y) (l y)
  tab : ∀ y f v, l y f ⬝ᵥ x y v = 0 ↔ Z f v
  xr : ∀ v a, Reg E H fun y => x y v a
  lr : ∀ f a, Reg E H fun y => l y f a
  P1 : ∀ g, Nat.card {f // Z f (.inr g)} = D + 1
  P2 : (∀ g g', Relation.ReflTransGen (Edg Z) g g') ∧ ∃ g g', Edg Z g g'
  P3 : ∀ y a z, (∀ f, Z f (.inl a) → (∃ g, Z f (.inr g)) → l y f ⬝ᵥ z = 0) → ∃ c : ℝ, z = c • x y (.inl a)

/-- the conclusion of the glue: polytopes Q_y with one lattice, more than N vertices, inside X'_y, the vertices A kept; one state y for EVERY realization, in which the vertices A stand as in X'_y; the faces of X'_y without a vertex in V_0 stay faces; the fields; the class space is S -/
def GlueOut {D : ℕ} (E H : Finset (MvPolynomial s ℚ)) {A G Φ : Type} (x : Basic E H → A ⊕ G → EV (D + 2)) (l : Basic E H → Φ → EV (D + 2)) (Z : Φ → A ⊕ G → Prop) (N : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (Q : Basic E H → V → Fin (D + 1) → ℝ) (e : A → V), Function.Injective e ∧ N < Fintype.card V ∧
    (∀ y, PU6.IsPolytope (Q y)) ∧ (∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl V)) ∧ (∀ y y', PU6.IsProjIso (Q y) (Q y') (Equiv.refl V) ↔ y = y') ∧
    (∀ (y) (κ : Type) [Fintype κ] (w : κ → Fin (D + 1) → ℝ) (σ : V ≃ κ), PU6.IsCombIso (Q y) w σ → ∃! y', PU6.IsProjIso (Q y') w σ) ∧
    (∀ (y) (κ : Type) (w : κ → Fin (D + 1) → ℝ) (σ : V ≃ κ), PU6.IsProjIso (Q y) w σ → ∃ (T : Eh (D + 1) ≃ₗ[ℝ] EV (D + 2)) (c : A → ℝ), (∀ a, 0 < c a ∧ T (hom w (σ (e a))) = c a • x y (.inl a)) ∧ ∀ f v, 0 ≤ l y f ⬝ᵥ T (hom w (σ v))) ∧
    (∀ ρ : Set A, (∀ v, (∀ f, (∀ a ∈ ρ, Z f (.inl a)) → Z f v) → v ∈ Sum.inl '' ρ) → ∀ y, PU6.IsFace (Q y) (e '' ρ)) ∧
    (∀ (y) (L : Subfield ℝ), (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin (D + 1) → ℝ) (σ : V ≃ κ), PU6.IsPolytope w ∧ PU6.IsProjIso (Q y) w σ ∧ ∀ v l, w v l ∈ L) ↔ ∀ i, y.1 i ∈ L) ∧
    (∀ v k, Reg E H fun y => Q y v k) ∧
    ∀ y0, ∃ Θ : PT4.G.Cls (Q y0) ≃ₜ Basic E H, PT4.G.Biregular Θ.toEquiv ∧ ∀ (w : PT4.G.Real (Q y0)) (y : Basic E H), Θ (PT4.G.cl w) = y ↔ PU6.IsProjIso (Q y) w.1 (Equiv.refl V)

/-- R10 (Theorem 20), for polytopes of dimension D + 1; D = 3 in the text. S is any non-empty basic set, closed or not -/
def GlueThm (D : ℕ) : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → ∀ (A G Φ : Type) [Fintype A] [Fintype G] [Fintype Φ]
  (x : Basic E H → A ⊕ G → EV (D + 2)) (l : Basic E H → Φ → EV (D + 2)) (Z : Φ → A ⊕ G → Prop), TopFam E H x l Z → ∀ N : ℕ, GlueOut E H x l Z N

/-! ## 6. Models and explicit functions, R6, R7, R11, R12 -/
/-- explicit functions -/
inductive Expl (E H : Finset (MvPolynomial s ℚ)) : (Basic E H → ℝ) → Prop
  | reg {f} : Reg E H f → Expl E H f
  | con {a : ℝ} : IsAlgebraic ℚ a → Expl E H fun _ => a
  | add {f f'} : Expl E H f → Expl E H f' → Expl E H fun y => f y + f' y
  | mul {f f'} : Expl E H f → Expl E H f' → Expl E H fun y => f y * f' y
  | inv {f} : Expl E H f → (∀ y, f y ≠ 0) → Expl E H fun y => (f y)⁻¹
  | sqrt {f} : Expl E H f → (∀ y, 0 < f y) → Expl E H fun y => Real.sqrt (f y)

end PT4.Jc
