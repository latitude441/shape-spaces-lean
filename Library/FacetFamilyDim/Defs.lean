/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Defs
public import Library.FacetFamilyEveryType.Good
public import Library.FacetFamilyEveryType.Depth
public import Library.FacetEveryType.Glue
public import Library.FacetFamilyEveryType.Forms
public import Library.FacetFamilyEveryType.Regdef
public import Library.Restriction.Defs
public import Library.FacetFamilyEveryType.Statereg
public import Library.FacetLists.Two
public import Library.FacetFamilyEveryType.HostLemma

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

WORDS. m = D + 2, D = dimension of the marked facet, D + 1 = dimension of the polytopes. S = Basic E H.
`FServedR`: one table of zeros and one lock for the whole family of hosts R_y, y in S; the vertices of R_y are regular over Q in y up to positive factors; the lock gives the point y of S over each field over which the data lie. `FGoodStarR`: one full box, the same for all S, N and all regular families in the box.
`FamHostR m`: for c continuous near p0 and (h0; p0 + c(p0) h0) a star, p0 is in the closure of the inner points of {p : (h0; p + c(p) h0) is good}.
`FamFacet D`: the end theorem for facets of dimension D.

Notes on the statements. Compared with `DenseHostA m` (finite lists): a list of k algebraic stars is replaced by a map S -> box regular over Q; "algebraic coordinates" is replaced by "regular over Q"; the state j is replaced by the point y; the centre can be any real star, as in d = 4. S is any non-empty basic set, not compact in general. Definitions, and their agreement with d = 4; nothing is proved here about hosts.

=== STATEMENTS
* FServedR : a regular family of stars over a basic set S has hosts with one table of zeros, regular vertices up to positive factors, and one lock that gives the point y of S over each field that holds the data.
* FGoodStarR : Near the star, in one box, every regular family of stars over every non-empty basic set is served, for every N. `FamHostR m` (the host lemma for families in R^m): for a function c that is continuous near p0 and a star (h0; p0 + c(p0) h0), the point p0 is in the closure of the interior of the set of all p for which (h0; p + c(p) h0) is good. `FamFacet D`: the end statement for facets of dimension D. For m = 5 and D = 3 they are the older statements (`fserved5`, `fgood5`, `fam5`), and there they hold.
* famHost5 : So it holds at m = 5: the hypothesis can be met
-/

/-! # Facet family dim: defs

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

namespace PT4.Fdm

open PT4.Dm PT4.Fp

/-- a family of hosts over S with one table, regular vertices and a lock that gives the point of S -/
def FServedR {m : ℕ} {s : Type} (E H : Finset (MvPolynomial s ℚ)) (N : ℕ) {I : Type} [Fintype I] (h : Basic E H → EV m) (p : Basic E H → I → EV m) : Prop :=
  ∃ (U S : Type) (_ : Fintype U) (_ : Fintype S) (x : Basic E H → U → EV m) (f : Basic E H → S → EV m) (Z : Option I ⊕ S → U → Prop),
    N ≤ Fintype.card U ∧ (∀ y, Dm.Pol (x y) (Dm.fct (h y) (p y) (f y))) ∧
    (∀ y g u, Dm.fct (h y) (p y) (f y) g ⬝ᵥ x y u = 0 ↔ Z g u) ∧
    (∀ y z, h y ⬝ᵥ z = 0 → (∀ e, 0 ≤ p y e ⬝ᵥ z) → ∀ σ, 0 ≤ f y σ ⬝ᵥ z) ∧
    (∀ u u', Z (.inl none) u → (∀ e, Z (.inl (some e)) u → Z (.inl (some e)) u') → u' = u) ∧
    (∀ u, ∃ κ : Basic E H → ℝ, (∀ y, 0 < κ y) ∧ ∀ a, Reg E H fun y => κ y * x y u a) ∧
    ∀ (w : U → EV m) (t : S → EV m), (∀ σ u, 0 ≤ t σ ⬝ᵥ w u ∧ (t σ ⬝ᵥ w u = 0 ↔ Z (.inr σ) u)) →
      ∃ (y : Basic E H) (Ψ : EV m ≃ₗ[ℝ] EV m) (c : U → ℝ), (∀ u, 0 < c u ∧ w u = c u • Ψ (x y u)) ∧ ∀ L : Subfield ℝ, (∀ u a, w u a ∈ L) → ∀ i, y.1 i ∈ L

/-- one box for all S, N and all regular families -/
def FGoodStarR {m : ℕ} {I : Type} [Fintype I] (h0 : EV m) (p0 : I → EV m) : Prop :=
  Dm.Star h0 p0 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → ∀ (N : ℕ) (h : Basic E H → EV m) (p : Basic E H → I → EV m),
    (∀ a, Reg E H fun y => h y a) → (∀ e a, Reg E H fun y => p y e a) → (∀ y a, |h y a - h0 a| < ε) → (∀ y e a, |p y e a - p0 e a| < ε) → FServedR E H N h p

/-- THE HOST LEMMA FOR FAMILIES IN R^m -/
def FamHostR (m : ℕ) : Prop := ∀ (I : Type) [Fintype I] (h0 : EV m) (p0 : I → EV m) (c : (I → EV m) → I → ℝ), (∀ᶠ p in 𝓝 p0, ContinuousAt c p) →
    Dm.Star h0 (fun e => p0 e + c p0 e • h0) → p0 ∈ _root_.closure (interior {p : I → EV m | FGoodStarR h0 fun e => p e + c p e • h0})

/-- THE END THEOREM FOR FACETS OF DIMENSION D -/
def FamFacet (D : ℕ) : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → ∀ (O : Type) [Fintype O] (F : Basic E H → O → Fin D → ℝ), (∀ y, PU6.IsPolytope (F y)) →
    (∀ y y', PU6.IsCombIso (F y) (F y') (Equiv.refl O)) → (∀ i k, Reg E H fun y => F y i k) → ∀ N : ℕ,
    ∃ (V : Type) (_ : Fintype V) (Q : Basic E H → V → Fin (D + 1) → ℝ) (e : O → V), N < Fintype.card V ∧
      (∀ y, PU6.IsPolytope (Q y)) ∧ (∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl V)) ∧ (∀ y y', PU6.IsProjIso (Q y) (Q y') (Equiv.refl V) ↔ y = y') ∧
      (∀ (y : Basic E H) (κ : Type) [Fintype κ] (w : κ → Fin (D + 1) → ℝ) (σ : V ≃ κ), PU6.IsCombIso (Q y) w σ → ∃! y', PU6.IsProjIso (Q y') w σ) ∧
      (∀ (y : Basic E H) (κ : Type) [Fintype κ] (w : κ → Fin (D + 1) → ℝ) (σ : V ≃ κ), PU6.IsCombIso (Q y) w σ → PU6.IsProjIso (Q y) w σ → Dm.FacetProj (F y) w (σ ∘ e)) ∧
      (∀ (y : Basic E H) (L : Subfield ℝ), (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin (D + 1) → ℝ) (σ : V ≃ κ), PU6.IsPolytope w ∧ PU6.IsProjIso (Q y) w σ ∧ ∀ v l, w v l ∈ L) ↔ ∀ i, y.1 i ∈ L) ∧
      (∀ v k, Reg E H fun y => Q y v k) ∧
      ∀ y0 : Basic E H, ∃ Θ : PT4.G.Cls (Q y0) ≃ₜ Basic E H, PT4.G.Biregular Θ.toEquiv ∧ ∀ (w : PT4.G.Real (Q y0)) (y : Basic E H), Θ (PT4.G.cl w) = y ↔ PU6.IsProjIso (Q y) w.1 (Equiv.refl V)

/-! ## The case d = 4 -/
theorem fserved5 {s : Type} {E H : Finset (MvPolynomial s ℚ)} {N : ℕ} {I : Type} [Fintype I] {h : Basic E H → EV 5} {p : Basic E H → I → EV 5} : FServedR E H N h p ↔ PT4.Fr.FServedR E H N h p := by
  unfold FServedR PT4.Fr.FServedR; simp only [Dm.Pol5, Dm.fct5]

theorem fgood5 {I : Type} [Fintype I] {h : EV 5} {p : I → EV 5} : FGoodStarR h p ↔ PT4.Fr.FGoodStarR h p := by
  unfold FGoodStarR PT4.Fr.FGoodStarR; simp only [Dm.Star5, fserved5]

theorem fam5 : FamHostR 5 ↔ PT4.Fr.FamHostR := by
  unfold FamHostR PT4.Fr.FamHostR; simp only [Dm.Star5, fgood5]

/-- so it holds at m = 5: the hypothesis can be met -/
theorem famHost5 : FamHostR 5 := fam5.2 PT4.Fm.famHostR

end PT4.Fdm
