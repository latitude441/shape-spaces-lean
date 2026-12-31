/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.BasicSys.Defs
public import Library.FacesAnyDim.MarkedFacets
public import Library.FacetAllDim.Def
public import Library.FacetEveryDimension.Defs
public import Library.FacetEveryType.Alg
public import Library.FacetFamilyDim.Defs
public import Library.FacetFamilyDim.Good
public import Library.FacetFamilyEveryType.Depth
public import Library.FacetFamilyEveryType.Good
public import Library.FacetLists.Reg
public import Library.NamelessSpaces.FactA
public import Library.NamelessSpaces.FactFrame
public import Library.NamelessSpaces.HostFacts
public import Library.NamelessSpaces.HostOwn
public import Library.NamelessSpaces.HostStrong
public import Library.NamelessSpaces.LargeHost
public import Library.NamelessSpaces.ShapeHost
public import Library.NamelessSpaces.StepExact
public import Library.NamelessSpaces.StrongShape
public import Library.NumberFields.Defs
public import Library.LargeHosts.Strata
public import Library.LargeHosts.OwnCaps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
(1) `strat_served`: the hosts of `families_host_own` for all sizes N₁ = M₁ = N have the clause that the facets of -h and of the p_i contain only caps. The counts of `strat_of` apply with one bound b for all N ≥ N₀, because the window, the caps of the arithmetic, the columns that are not integers and the upper caps do not depend on N.
(2) `good_strat`, `host_prop`: for a dense set of lists p near p⁰ the star of h⁰ with the forms p_i + c_i(p)h⁰ is a star of the construction, and each has a neighbourhood of such lists. By (1) it is a stratified good star.
(3) `strat_open`: if ε serves for a star, then ε/2 serves for each star with coefficients at a distance less than ε/2.
(4) `strat_tr`: a linear bijection with rational matrix and positive rational factors at the p_i take regular families near the image star to regular families near the star; carry the hosts forward. The table of vertices and facets does not change.
(5) `star_std`, `strat_ex`: the form h = the last coordinate with p_i = the other coordinates is a star over a simplex: the set h = 0, p_i ≥ 0 is the cone over a simplex with one facet for each i, and a vector with h < 0 and all p_i > 0 exists. (2) with c = 0 gives stratified good stars near it.

Notes on the statements. No cited theorem. `HostsT` is the notion of hosts of the library, with the names of its parts.

=== STATEMENTS
* host_prop : let h⁰ be a form on ℝ^(r+5), p⁰ a finite list of forms and c_i functions of such lists, continuous near p⁰, such that h⁰ with the forms p⁰_i + c_i(p⁰)h⁰ is a star. Arbitrarily near p⁰ there are non-empty open sets of lists p such that h⁰ with the forms p_i + c_i(p)h⁰ is a stratified good star.
* strat_tr : the image of a stratified good star under a rational linear bijection, with positive rational factors at the p_i, is one.
* StratGood.good : a stratified good star is good.
* strat_ex : for each r there is a stratified good star, so the proposition is not empty.
-/

/-! # Hosts of every large size: the host proposition -/

open Module Matrix Filter Topology PT4.Ari
open scoped Classical

set_option linter.unusedSectionVars false

namespace PL.HostP
open PT4.Dm (EV Pol Star fct)
open PT4.Dim (FF Ix)
open PT4.Fp (Reg)
open PT4.Fa
open PT4.Pa (iv eqm iv_mul mul_iv box box1 box_nhds)
open PT4.Fdm PT4.Fdm.W.Big
open PL.N2.Ex

noncomputable instance {a b r : ℕ} {K : Type} [Fintype K] : Fintype (Nm a b r K) :=
  Fintype.ofInjective (β := Fin a ⊕ Fin b ⊕ (Fin r × Bool) ⊕ K) (fun | .a i => .inl i | .b j => .inr (.inl j) | .c i t => .inr (.inr (.inl (i, t))) | .k k => .inr (.inr (.inr k))) fun u v h => by
    rcases u with i | j | ⟨i, t⟩ | k <;> rcases v with i' | j' | ⟨i', t'⟩ | k' <;> simp at h ⊢ <;> exact h

/-- HOSTS WITH THEIR TABLE: (H1), (H2), (H3) for the family h_y, p_(y,e), with the vertex vectors x_y, the further facet forms f_y and the table Z of vertices and facets, which does not depend on y; the facet `.inl none` is that of -h_y, `.inl (some e)` that of p_(y,e), `.inr σ` that of f_(y,σ) -/
def HostsT {m : ℕ} {s : Type} (E H : Finset (MvPolynomial s ℚ)) {I U S : Type} [Fintype I] [Fintype U] [Fintype S] (h : Basic E H → EV m) (p : Basic E H → I → EV m) (x : Basic E H → U → EV m) (f : Basic E H → S → EV m) (Z : Option I ⊕ S → U → Prop) : Prop :=
  (∀ u a, Reg E H fun y => x y u a) ∧ (∀ y, Pol (x y) (fct (h y) (p y) (f y))) ∧ (∀ y g u, fct (h y) (p y) (f y) g ⬝ᵥ x y u = 0 ↔ Z g u) ∧
    (∀ y z, h y ⬝ᵥ z = 0 → (∀ e, 0 ≤ p y e ⬝ᵥ z) → ∀ σ, 0 ≤ f y σ ⬝ᵥ z) ∧
    (∀ u u', Z (.inl none) u → (∀ e, Z (.inl (some e)) u → Z (.inl (some e)) u') → u' = u) ∧
    ∀ (w : U → EV m) (t : S → EV m), (∀ σ u, 0 ≤ t σ ⬝ᵥ w u ∧ (t σ ⬝ᵥ w u = 0 ↔ Z (.inr σ) u)) →
      ∃ (y : Basic E H) (Ψ : EV m ≃ₗ[ℝ] EV m) (c : U → ℝ), (∀ u, 0 < c u ∧ w u = c u • Ψ (x y u)) ∧ ∀ L : Subfield ℝ, (∀ u a, w u a ∈ L) → ∀ i, y.1 i ∈ L

/-- this is the definition of hosts of the library, with the names of its parts -/
theorem hosts_iff {m : ℕ} {s : Type} {E H : Finset (MvPolynomial s ℚ)} {I U : Type} [Fintype I] [Fintype U] {h : Basic E H → EV m} {p : Basic E H → I → EV m} {x : Basic E H → U → EV m} :
    PT4.Fdm.W.Big.Hosts E H h p x ↔ ∃ (S : Type) (_ : Fintype S) (f : Basic E H → S → EV m) (Z : Option I ⊕ S → U → Prop), HostsT E H h p x f Z :=
  ⟨fun ⟨a, S, fS, f, Z, k⟩ => ⟨S, fS, f, Z, a, k⟩, fun ⟨S, fS, f, Z, a, k⟩ => ⟨a, S, fS, f, Z, k⟩⟩

/-- THE FAMILY HAS ASYMPTOTICALLY STRATIFIED HOSTS: there are f ≥ 1, b and N₀, chosen before N, such that for EVERY N ≥ N₀ the family has hosts with more than N vertices whose vertices are the sides a_i (i < N + 101 + f), b_j (j < N + 101), the cube forms and caps, and whose table of vertices and facets satisfies the incidence bounds `Strat` with f and b; the table does not depend on y -/
def StratServed {r : ℕ} {s : Type} (E H : Finset (MvPolynomial s ℚ)) {I : Type} [Fintype I] (h : Basic E H → EV (r + 5)) (p : Basic E H → I → EV (r + 5)) : Prop :=
  ∃ f b N0 : ℕ, 1 ≤ f ∧ ∀ N, N0 ≤ N → ∃ (K S : Type) (_ : Fintype K) (_ : Fintype S) (x : Basic E H → Nm (N + 101 + f) (N + 101) r K → EV (r + 5)) (q : Basic E H → S → EV (r + 5)) (Z : Option I ⊕ S → Nm (N + 101 + f) (N + 101) r K → Prop),
    N < Fintype.card (Nm (N + 101 + f) (N + 101) r K) ∧ HostsT E H h p x q Z ∧ Strat Z (fun φ => ∃ o, φ = .inl o) b

/-- STRATIFIED GOOD STARS: for some ε > 0 each regular family of stars over a non-empty basic set, with coefficients nearer than ε to those of the star, has asymptotically stratified hosts -/
def StratGood {r : ℕ} {I : Type} [Fintype I] (h0 : EV (r + 5)) (p0 : I → EV (r + 5)) : Prop :=
  Star h0 p0 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → ∀ (h : Basic E H → EV (r + 5)) (p : Basic E H → I → EV (r + 5)),
    (∀ a, Reg E H fun y => h y a) → (∀ e a, Reg E H fun y => p y e a) → (∀ y a, |h y a - h0 a| < ε) → (∀ y e a, |p y e a - p0 e a| < ε) → StratServed E H h p

/-- the facts with a larger bound -/
theorem facts_mono {r : ℕ} {H : Host r} {b c : ℕ} (F : H.Facts b) (h : b ≤ c) (big : 2 ^ (r + 8) * (c + 1) ≤ H.N) : H.Facts c where
  fb := F.fb.trans h
  row z := (F.row z).trans (by omega)
  col x := (F.col x).trans (by omega)
  c1A := F.c1A
  c1B := F.c1B
  c2A := F.c2A
  c2B := F.c2B
  c3A x k := (F.c3A x k).trans (by omega)
  c3B x k := (F.c3B x k).trans (by omega)
  c4A x k := (F.c4A x k).trans h
  c4B x k := (F.c4B x k).trans h
  d1 k := (F.d1 k).trans h
  d2 := ⟨F.d2.1, F.d2.2.trans h⟩
  d3 := F.d3
  d3A := F.d3A
  d3B := F.d3B
  e := F.e
  f := F.f
  big := big

/-- new names for the vertices -/
theorem HostsT.rn {m : ℕ} {s : Type} {E H : Finset (MvPolynomial s ℚ)} {I U V S : Type} [Fintype I] [Fintype U] [Fintype V] [Fintype S] {h : Basic E H → EV m} {p : Basic E H → I → EV m} {x : Basic E H → U → EV m} {f : Basic E H → S → EV m}
    {Z : Option I ⊕ S → U → Prop} (T : HostsT E H h p x f Z) (e : V ≃ U) : HostsT E H h p (fun y v => x y (e v)) f fun φ v => Z φ (e v) := by
  obtain ⟨a, P, t, h2, h2', h3⟩ := T
  refine ⟨fun v => a (e v), fun y => PT4.Dma.pol_rn (P y) e (Equiv.refl _), fun y g v => t y g (e v), h2, fun u u' k1 k2 => e.injective (h2' _ _ k1 k2), fun w q hq => ?_⟩
  obtain ⟨y, Ψ, c, hc, hL⟩ := h3 (fun u => w (e.symm u)) q fun σ u => by have := hq σ (e.symm u); dsimp only at this; rwa [e.apply_symm_apply] at this
  exact ⟨y, Ψ, fun v => c (e v), fun v => by have := hc (e v); rwa [e.symm_apply_apply] at this, fun L hL' => hL L fun u a => hL' _ a⟩

/-- THE JOIN: hosts from the construction for all sizes, with only upper caps on the glued facets, are asymptotically stratified hosts -/
theorem strat_served {r : ℕ} {s : Type} {E H : Finset (MvPolynomial s ℚ)} (hne : (Basic E H).Nonempty) {I : Type} [Fintype I] {h : Basic E H → EV (r + 5)} {p : Basic E H → I → EV (r + 5)} (V : FServedO E H h p) : StratServed E H h p := by
  obtain ⟨KU, _, D, Γ, O, -, k⟩ := V
  obtain ⟨y0⟩ : Nonempty (Basic E H) := hne.to_subtype
  let Sr := srcSh D O y0
  obtain ⟨b0, hb⟩ := Src.lem_facts Sr
  let b := max b0 (bW Sr)
  refine ⟨Sr.f, b, 2 ^ (r + 8) * (b + 1) + Sr.L + 10, Sr.f1, fun N hN0 => ?_⟩
  have hN : Sr.L + 10 ≤ N := by omega
  have big : 2 ^ (r + 8) * (b + 1) ≤ N := by omega
  have hL : D.L ≤ N := by have : D.L + 10 ≤ N := hN; omega
  have F0 := (hb N hN ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (le_max_left _ _) 1)).trans big)).2.2.1
  let Ho := Sr.host N hN
  have F : Ho.Facts b := facts_mono F0 (le_max_left _ _) big
  obtain ⟨fU, -, own, Hh⟩ := k N N hL hL
  obtain ⟨S, fS, f, Z, T⟩ := hosts_iff.1 Hh
  let en := Equiv.ofBijective _ (nmE_bij D O y0 hN)
  let e1 := (nmEq Ho).symm.trans en
  have PP := T.2.1 y0
  have tb := T.2.2.1 y0
  obtain ⟨e, he, p1, p2⟩ := facets_Q D O y0 hN (Γ y0) (Equiv.refl _) (x := fun a => Γ y0 (D.lst N N y0 a)) (fun a => rfl) PP
  have ee : ∀ u : Ho.U, e (en u) = u := fun u => en.injective (he (en u))
  let Z' : Option I ⊕ S → Ho.U → Prop := fun φ u => Z φ (en u)
  have P1 : ∀ φ, ∃ q ∈ Ho.Ex, ∀ u, Z' φ u ↔ Ho.fn u q = 0 := fun φ => by
    obtain ⟨q, hq, h⟩ := p1 φ
    exact ⟨q, hq, fun u => by have := (tb φ (en u)).symm.trans (h (en u)); rwa [ee] at this⟩
  have P2 : ∀ q ∈ Ho.Ex, ∃ φ, ∀ u, Z' φ u ↔ Ho.fn u q = 0 := fun q hq => by
    obtain ⟨φ, h⟩ := p2 q hq
    exact ⟨φ, fun u => by have := (tb φ (en u)).symm.trans (h (en u)); rwa [ee] at this⟩
  have inj : ∀ φ φ', (∀ u, Z' φ u ↔ Z' φ' u) → φ = φ' := fun φ φ' hh => by
    obtain ⟨c, hc⟩ := PP.kf φ (PT4.Dm.fct (h y0) (p y0) (f y0) φ') fun a ha => by
      obtain ⟨u, rfl⟩ := en.surjective a
      exact (tb φ' (en u)).2 ((hh u).1 ((tb φ (en u)).1 ha))
    exact (PP.jf _ _ _ hc).symm
  have hown : ∀ φ : Option I ⊕ S, (∃ o, φ = .inl o) → ∀ u, Z' φ u → ¬ (Ho.sideU u ∨ Ho.cubeU u) := by
    rintro _ ⟨o, rfl⟩ u hu
    have h0 := (tb (.inl o) (en u)).2 hu
    obtain ⟨k', hk⟩ := own y0 (en u) (by
      rcases o with _ | i
      · left
        have h0 : (-h y0) ⬝ᵥ Γ y0 (D.lst N N y0 (en u)) = 0 := h0
        rw [neg_dotProduct] at h0; exact neg_eq_zero.1 h0
      · exact Or.inr ⟨i, h0⟩)
    have hk : nmE D O y0 hN u = .l k' := hk
    rcases u with u | u | ⟨u, _ | _⟩ | (u | u) | u
    · exact absurd hk (by simp [nmE])
    · exact absurd hk (by simp [nmE])
    · exact absurd hk (by simp [nmE])
    · exact absurd hk (by simp [nmE])
    · exact absurd hk (by simp [nmE])
    · exact absurd hk (by simp [nmE])
    · rintro (h | h) <;> exact h
  have Sf := strat_of P1 P2 F inj (fun φ => ∃ o, φ = .inl o) hown (x_zero Sr hN) (x_low Sr hN) (x_high Sr hN) ((mixed_le Sr hN).trans (le_max_right _ _))
  refine ⟨Ho.Kn ⊕ Ho.Ku, S, inferInstance, fS, fun y u => Γ y (D.lst N N y (e1 u)), f, fun φ u => Z φ (e1 u), ?_, T.rn e1, Sf⟩
  have := Fintype.card_le_of_injective (fun i : Fin (N + 101 + Sr.f) => (Nm.a i : Nm (N + 101 + Sr.f) (N + 101) r (Ho.Kn ⊕ Ho.Ku))) fun i j h => Nm.a.inj h
  rw [Fintype.card_fin] at this; omega

/-- each good star of the construction is a stratified good star -/
theorem good_strat {r : ℕ} {I : Type} [Fintype I] {h0 : EV (r + 5)} {p0 : I → EV (r + 5)} (G : FGoodStarO h0 p0) : StratGood h0 p0 := by
  obtain ⟨S, ε, e, k⟩ := G
  exact ⟨S, ε, e, fun s _ E H hne h p a b c d => strat_served hne (k s E H hne h p a b c d)⟩

/-- THE ASYMPTOTICALLY STRATIFIED HOST PROPOSITION. Let h0 be a form on R^(r+5), p0 a finite list of forms and c_i functions of such lists, continuous near p0, such that h0 with the forms p0_i + c_i(p0) h0 is a star. Then arbitrarily near p0 there are non-empty open sets of lists p such that h0 with the forms p_i + c_i(p) h0 is a stratified good star. -/
theorem host_prop (r : ℕ) (I : Type) [Fintype I] (h0 : EV (r + 5)) (p0 : I → EV (r + 5)) (c : (I → EV (r + 5)) → I → ℝ) (hc : ∀ᶠ p in 𝓝 p0, ContinuousAt c p) (hs : Star h0 fun e => p0 e + c p0 e • h0) :
    p0 ∈ closure (interior {p : I → EV (r + 5) | StratGood h0 fun e => p e + c p e • h0}) :=
  closure_mono (interior_mono fun _ hp => good_strat hp) (families_host_own r I h0 p0 c hc hs)

/-- stratified good stars are good in the sense of the host theorem: hosts for each number N -/
theorem StratGood.good {r : ℕ} {I : Type} [Fintype I] {h0 : EV (r + 5)} {p0 : I → EV (r + 5)} (G : StratGood h0 p0) : FGoodStarR h0 p0 := by
  obtain ⟨S, ε, e, k⟩ := G
  refine ⟨S, ε, e, fun s _ E H hne N h p a b c d => ?_⟩
  obtain ⟨f, b', N0, -, hN⟩ := k s E H hne h p a b c d
  obtain ⟨K, S, _, fS, x, q, Z, big, ⟨rg, k1, k2, k3, k4, k5⟩, -⟩ := hN (max N N0) (le_max_right _ _)
  exact ⟨_, S, inferInstance, fS, x, q, Z, (le_max_left _ _).trans big.le, k1, k2, k3, k4, fun u => ⟨fun _ => 1, fun _ => one_pos, fun a => by simp only [one_mul]; exact rg u a⟩, k5⟩

/-- stability 1: a star near a stratified good star is one -/
theorem strat_open {r : ℕ} {I : Type} [Fintype I] {h : EV (r + 5)} {p : I → EV (r + 5)} (G : StratGood h p) : ∀ᶠ x : EV (r + 5) × (I → EV (r + 5)) in 𝓝 (h, p), Star x.1 x.2 → StratGood x.1 x.2 := by
  obtain ⟨-, ε, ε0, H⟩ := G
  have n1 : ∀ᶠ q : EV (r + 5) in 𝓝 h, ∀ a, |q a - h a| < ε / 2 := by
    refine Filter.eventually_all.2 fun a => ?_
    have := Metric.tendsto_nhds.1 ((continuous_apply a).tendsto h) (ε / 2) (half_pos ε0)
    exact this
  filter_upwards [(continuous_fst.tendsto (h, p)).eventually n1, (continuous_snd.tendsto (h, p)).eventually (box_nhds p (half_pos ε0))] with x h1 h2 S
  have tri : ∀ {a b c : ℝ}, |a - b| < ε / 2 → |b - c| < ε / 2 → |a - c| < ε := fun {a b c} h1 h2 => by
    calc |a - c| = |(a - b) + (b - c)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  exact ⟨S, ε / 2, half_pos ε0, fun s _ E H' hne hj pj ah ap nh np => H s E H' hne hj pj ah ap (fun j a => tri (nh j a) (h1 a)) fun j e a => tri (np j e a) (h2 e a)⟩

/-- the change of E: the same table, so the same bounds -/
theorem StratServed.gl {r : ℕ} {s : Type} {E H : Finset (MvPolynomial s ℚ)} {I : Type} [Fintype I] {h h' : Basic E H → EV (r + 5)} {p p' : Basic E H → I → EV (r + 5)} (D : StratServed E H h' p')
    {M : Basic E H → Matrix (Fin (r + 5)) (Fin (r + 5)) ℝ} (Md : ∀ y, (M y).det ≠ 0) (Mr : ∀ i j, Reg E H fun y => M y i j) (a : Basic E H → ℝ) (b : Basic E H → I → ℝ) (a0 : ∀ j, 0 < a j) (b0 : ∀ j e, 0 < b j e)
    (hh : ∀ j y, h j ⬝ᵥ y = a j * (h' j ⬝ᵥ (M j *ᵥ y))) (hp : ∀ j e y, p j e ⬝ᵥ y = b j e * (p' j e ⬝ᵥ (M j *ᵥ y))) : StratServed E H h p := by
  obtain ⟨f, c, N0, f1, k⟩ := D
  have dotr : ∀ (x : Basic E H → EV (r + 5)) (_ : ∀ a, Reg E H fun y => x y a) i, Reg E H fun y => (eqm (Md y)).symm (x y) i := fun x hx i => by
    show Reg E H fun y => iv (M y) i ⬝ᵥ x y
    exact Reg.dot (Reg.iv Mr Md i) hx
  refine ⟨f, c, N0, f1, fun N hN => ?_⟩
  obtain ⟨K, S, fK, fS, x, q, Z, big, ⟨rg, k1, k2, k3, k4, k5⟩, st⟩ := k N hN
  obtain ⟨f', g1, g2, g3⟩ := gl_core k1 k2 k3 (fun j => eqm (Md j)) a b a0 b0 hh hp
  refine ⟨K, S, fK, fS, fun y u => (eqm (Md y)).symm (x y u), f', Z, big, ⟨fun u a => dotr _ (rg u) a, g1, g2, g3, k4, fun w t ht => ?_⟩, st⟩
  obtain ⟨y, Ψ, c, hc, hL⟩ := k5 w t ht
  exact ⟨y, (eqm (Md y)).trans Ψ, c, fun u => ⟨(hc u).1, by rw [(hc u).2]; congr 1; show _ = Ψ (eqm (Md y) ((eqm (Md y)).symm _)); rw [LinearEquiv.apply_symm_apply]⟩, hL⟩

/-- stability 2: the image of a stratified good star under a linear bijection with rational matrix M, with positive rational factors b_i at the forms p_i, is one -/
theorem strat_tr {r : ℕ} {I : Type} [Fintype I] {h h' : EV (r + 5)} {p p' : I → EV (r + 5)} (G : StratGood h p) (S' : Star h' p') {M : Matrix (Fin (r + 5)) (Fin (r + 5)) ℝ} (hM : M.det ≠ 0) (Ma : ∀ i j, M i j ∈ RQ)
    {b : I → ℝ} (b0 : ∀ e, 0 < b e) (ba : ∀ e, b e ∈ RQ) (hh : h' ᵥ* M = h) (hp : ∀ e, b e • (p' e ᵥ* M) = p e) : StratGood h' p' := by
  obtain ⟨-, ε, ε0, H⟩ := G
  have c1 : Continuous fun h : EV (r + 5) => h ᵥ* M := continuous_pi fun j => show Continuous fun h : EV (r + 5) => ∑ i, h i * M i j by fun_prop
  have c2 : Continuous fun (p : I → EV (r + 5)) e => b e • (p e ᵥ* M) := by
    refine continuous_pi fun e => ?_
    exact (c1.comp (continuous_apply e)).const_smul (b e)
  have n1 : {q : EV (r + 5) | ∀ a, |(q ᵥ* M) a - h a| < ε} ∈ 𝓝 h' := by
    have := box_nhds (ι := Unit) (fun _ => h' ᵥ* M) ε0
    have c3 : Continuous fun (q : EV (r + 5)) (_ : Unit) => q ᵥ* M := continuous_pi fun _ => c1
    refine (c3.continuousAt.eventually this).mono fun q hq a => ?_
    rw [← hh]; exact hq () a
  have n2 : {q : I → EV (r + 5) | ∀ e a, |(b e • (q e ᵥ* M)) a - p e a| < ε} ∈ 𝓝 p' := by
    have := box_nhds (fun e => b e • (p' e ᵥ* M)) ε0
    refine (c2.continuousAt.eventually this).mono fun q hq e a => ?_
    rw [← hp]; exact hq e a
  obtain ⟨ε1, e1, B1⟩ := box1 n1
  obtain ⟨ε2, e2, B2⟩ := box n2
  refine ⟨S', min ε1 ε2, lt_min e1 e2, fun s _ E H' hne hj pj ah ap nh np => ?_⟩
  have rm : ∀ (z : Basic E H' → EV (r + 5)), (∀ a, Reg E H' fun y => z y a) → ∀ a, Reg E H' fun y => (z y ᵥ* M) a := fun z hz a => by
    show Reg E H' fun y => ∑ i, z y i * M i a
    exact Reg.sum _ fun i => (hz i).mul (reg_rq (Ma i a))
  have := H s E H' hne (fun j => hj j ᵥ* M) (fun j e => b e • (pj j e ᵥ* M)) (rm hj ah)
    (fun e a => (reg_rq (ba e)).mul (rm (fun y => pj y e) (ap e) a))
    (fun j a => B1 (hj j) (fun a => (nh j a).trans_le (min_le_left _ _)) a) (fun j e a => B2 (pj j) (fun e a => (np j e a).trans_le (min_le_right _ _)) e a)
  have dv : (iv M).det ≠ 0 := by
    intro k; have := congrArg Matrix.det (iv_mul hM); rw [Matrix.det_mul, k, zero_mul, Matrix.det_one] at this; exact zero_ne_one this
  have key : ∀ (z y : EV (r + 5)), (z ᵥ* M) ⬝ᵥ (iv M *ᵥ y) = z ⬝ᵥ y := fun z y => by
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, mul_iv hM, Matrix.one_mulVec]
  exact this.gl (M := fun _ => iv M) (fun _ => dv) (fun i j => reg_rq (su_iv RQ Ma i j)) (fun _ => 1) (fun _ e => (b e)⁻¹) (fun _ => one_pos) (fun _ e => inv_pos.2 (b0 e)) (fun j y => by rw [one_mul, key])
    fun j e y => by rw [smul_dotProduct, key, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (b0 e).ne', one_mul]

/-- the star over a simplex: h the last coordinate, p_i the other coordinates -/
theorem star_std (m : ℕ) : Star (m := m + 1) (Pi.single (Fin.last m) 1) fun i : Fin m => Pi.single i.castSucc 1 where
  pt y h1 h2 := by
    simp only [single_dotProduct, one_mul] at h1 h2
    funext i; rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    exacts [h2 j, h1]
  ind y _ _ _ a c _ h := by
    have e : ∀ i : Fin m, (∑ e, c e • (Pi.single e.castSucc 1 : Fin (m + 1) → ℝ)) i.castSucc = c i := fun i => by
      rw [Finset.sum_apply, Finset.sum_eq_single i (fun b _ hb => ?_) fun h => absurd (Finset.mem_univ i) h]
      · simp
      · simp [hb.symm]
    have l : (∑ e, c e • (Pi.single e.castSucc 1 : Fin (m + 1) → ℝ)) (Fin.last m) = 0 := by
      rw [Finset.sum_apply]; refine Finset.sum_eq_zero fun b _ => ?_
      simp [(Fin.castSucc_lt_last b).ne']
    refine ⟨?_, fun i => ?_⟩
    · have := congrFun h (Fin.last m); rw [Pi.add_apply, l] at this; simpa using this
    · have := congrFun h i.castSucc; rw [Pi.add_apply, e] at this; simpa [Pi.single_apply, (Fin.castSucc_lt_last i).ne] using this
  fac e := by
    refine ⟨fun i => if i = Fin.last m ∨ i = e.castSucc then 0 else 1, ?_, ?_, fun e' h => ?_⟩
    · simp [single_dotProduct]
    · simp [single_dotProduct]
    · simp [single_dotProduct, h, (Fin.castSucc_lt_last e').ne]
  up := by
    refine ⟨fun i => if i = Fin.last m then -1 else 1, ?_, fun e => ?_⟩
    · simp [single_dotProduct]
    · simp [single_dotProduct, (Fin.castSucc_lt_last e).ne]

/-- stratified good stars exist for each d ≥ 4, so the proposition is not empty -/
theorem strat_ex (r : ℕ) : ∃ p : Fin (r + 4) → EV (r + 5), StratGood (Pi.single (Fin.last (r + 4)) 1) p := by
  have h := host_prop r (Fin (r + 4)) (Pi.single (Fin.last (r + 4)) 1) (fun i => Pi.single i.castSucc 1) (fun _ _ => 0) (Filter.Eventually.of_forall fun _ => continuousAt_const) (by simpa using star_std (r + 4))
  obtain ⟨p, hp⟩ := closure_nonempty_iff.1 ⟨_, h⟩
  have := interior_subset hp
  exact ⟨_, this⟩

end PL.HostP
