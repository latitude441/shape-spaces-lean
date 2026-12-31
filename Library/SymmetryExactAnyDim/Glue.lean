/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Real

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The glueing for a core without a marked facet, with the two cases at an edge.
WORDS. K = the states, A j p = the forms of the core in the state j, h j v = the cap of the corner v, r v i = the names of the forms of the star at v, x v j u and s v j sg = the vertices and the hidden facets of the host at v. `XS`: all vertices, `HS`: all facets, `TS`: the table of the zeros.
(`glueS`) A vector y with all forms >= 0: if all caps are >= 0 at y, then y is a sum of vectors on the caps (k1), and these are sums of host vertices; else y is in one host. The other clauses are read off at one host, since each form is > 0 at the vertices of the hosts that do not have it (far). (`realS`) The lock at v gives a state J v and a linear bijection Ps_v. A form with the zeros of a second facet p is a positive multiple of p after Ps_v. At an edge v, v' the frame lemma for Ps_(v')^(-1) Ps_v leaves two cases. Case 1: J v = J v', Ps_v = a Ps_v'. Case 2: a vertex u of the host at v and a vertex u' of the host at v' go to one ray; then two different names of the realization are on one ray, so they have the same zeros, against the table. The graph is connected. (`distS`) the same at one edge.

Notes on the statements. Every realization with names; no nearness, no compactness. No cited theorem.

=== STATEMENTS
* XS, HS, TS : The glueing for a core without a marked facet, with the two cases at an edge. WORDS: K = the states, A j p = the forms of the core in the state j, h j v = the cap of the corner v, r v i = the names of the forms of the star at v, x v j u and s v j sg = the vertices and the hidden facets of the host at v.
* realS : EVERY REALIZATION is an image of one state
* glue_endS : THE END FORM: polytopes w j with one lattice; each realization of the lattice is equivalent to exactly one w j
-/

/-! # Symmetry exact any dim: glue

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Syd

open PT4.Dm PT4Fin PT4.Sm2

open PT4.Du (Dc Eqv Cht)

section

variable {D : ℕ} {K P C I : Type} [Fintype P] [Fintype C] [Fintype I] {U S : C → Type} [∀ v, Fintype (U v)] [∀ v, Fintype (S v)]

/-- what the glueing uses of the core; Case 2 of the frame lemma is the second part of `frame` -/
structure GeoS (A : K → P → EV (D + 2)) (h : K → C → EV (D + 2)) (r : C → I → P) (adj : C → C → Prop) (x : ∀ v, K → U v → EV (D + 2)) : Prop where
  ln : ∀ j, ∃ l : EV (D + 2), ∀ y, y ≠ 0 → (∀ p, 0 ≤ A j p ⬝ᵥ y) → 0 < l ⬝ᵥ y
  cov : ∀ p, ∃ v i, r v i = p
  k1 : ∀ j y, (∀ p, 0 ≤ A j p ⬝ᵥ y) → (∀ v, 0 ≤ h j v ⬝ᵥ y) → ∃ z : C → EV (D + 2), (∀ v, h j v ⬝ᵥ z v = 0 ∧ ∀ i, 0 ≤ A j (r v i) ⬝ᵥ z v) ∧ y = ∑ v, z v
  far : ∀ j v y, y ≠ 0 → h j v ⬝ᵥ y ≤ 0 → (∀ i, 0 ≤ A j (r v i) ⬝ᵥ y) → (∀ p, (∀ i, r v i ≠ p) → 0 < A j p ⬝ᵥ y) ∧ ∀ v', v' ≠ v → 0 < h j v' ⬝ᵥ y
  frame : ∀ v v', adj v v' → ∀ j j' (Θ : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)), (∀ i i', r v i = r v' i' → ∃ c : ℝ, 0 < c ∧ ∀ y, A j' (r v i) ⬝ᵥ Θ y = c * (A j (r v i) ⬝ᵥ y)) →
    (j = j' ∧ ∃ c : ℝ, 0 < c ∧ ∀ y, Θ y = c • y) ∨ ∃ (u : U v) (u' : U v') (c : ℝ), Θ (x v j u) = c • x v' j' u'
  con : ∀ v v', Relation.ReflTransGen adj v v'
  edge : ∃ v v', adj v v'
  irr : ∀ v v', adj v v' → v ≠ v'

variable {A : K → P → EV (D + 2)} {h : K → C → EV (D + 2)} {r : C → I → P} {adj : C → C → Prop}
  {x : ∀ v, K → U v → EV (D + 2)} {s : ∀ v, K → S v → EV (D + 2)} {Z : ∀ v, Option I ⊕ S v → U v → Prop}

def XS (x : ∀ v, K → U v → EV (D + 2)) (j : K) (q : Σ v, U v) : EV (D + 2) := x q.1 j q.2

def HS (A : K → P → EV (D + 2)) (s : ∀ v, K → S v → EV (D + 2)) (j : K) : P ⊕ (Σ v, S v) → EV (D + 2)
  | .inl p => A j p
  | .inr q => s q.1 j q.2

def TS (r : C → I → P) (Z : ∀ v, Option I ⊕ S v → U v → Prop) : P ⊕ (Σ v, S v) → (Σ v, U v) → Prop
  | .inl p, q => ∃ i, r q.1 i = p ∧ Z q.1 (.inl (some i)) q.2
  | .inr t, q => ∃ u : U t.1, q = ⟨t.1, u⟩ ∧ Z t.1 (.inr t.2) u

variable (HH : Hst A h r x s Z) (GG : GeoS A h r adj x)

include HH GG

theorem xs_far (v j u) : (∀ p, (∀ i, r v i ≠ p) → 0 < A j p ⬝ᵥ x v j u) ∧ ∀ v', v' ≠ v → 0 < h j v' ⬝ᵥ x v j u :=
  GG.far j v _ (x_ne HH v j u) (x_h HH v j u) (x_r HH v j u)

theorem xs_A (v j u p) : 0 ≤ A j p ⬝ᵥ x v j u := by
  by_cases q : ∃ i, r v i = p
  · obtain ⟨i, rfl⟩ := q; exact x_r HH v j u i
  · push Not at q; exact ((xs_far HH GG v j u).1 p q).le

theorem HS_nn (j F V) : 0 ≤ HS A s j F ⬝ᵥ XS x j V := by
  obtain ⟨v', u⟩ := V
  rcases F with p | ⟨v, σ⟩
  · exact xs_A HH GG v' j u p
  · by_cases e : v = v'
    · subst e; exact (HH.pol v j).nn (.inr σ) u
    · exact (PT4.Dm.out HH v j σ (fun p => xs_A HH GG v' j u p) ((xs_far HH GG v' j u).2 v e)).le

theorem HS_tab (j F V) : HS A s j F ⬝ᵥ XS x j V = 0 ↔ TS r Z F V := by
  obtain ⟨v', u⟩ := V
  rcases F with p | ⟨v, σ⟩
  · show A j p ⬝ᵥ x v' j u = 0 ↔ ∃ i, r v' i = p ∧ Z v' (.inl (some i)) u
    constructor
    · intro e
      by_cases q : ∃ i, r v' i = p
      · obtain ⟨i, rfl⟩ := q; exact ⟨i, rfl, (HH.tab v' j (.inl (some i)) u).1 e⟩
      · push Not at q; exact absurd e ((xs_far HH GG v' j u).1 p q).ne'
    · rintro ⟨i, rfl, hz⟩; exact (HH.tab v' j (.inl (some i)) u).2 hz
  · show s v j σ ⬝ᵥ x v' j u = 0 ↔ ∃ u0 : U v, (⟨v', u⟩ : Σ v, U v) = ⟨v, u0⟩ ∧ Z v (.inr σ) u0
    by_cases e : v = v'
    · subst e
      refine (HH.tab v j (.inr σ) u).trans ⟨fun hz => ⟨u, rfl, hz⟩, ?_⟩
      rintro ⟨u0, q, hz⟩
      obtain rfl : u = u0 := by simpa using q
      exact hz
    · refine iff_of_false (PT4.Dm.out HH v j σ (fun p => xs_A HH GG v' j u p) ((xs_far HH GG v' j u).2 v e)).ne' ?_
      rintro ⟨u0, q, -⟩; exact e (congrArg Sigma.fst q).symm

/-- the double description -/
theorem glueS (j : K) : Pol (XS x j) (HS A s j) := by
  classical
  obtain ⟨l, hl⟩ := GG.ln j
  have lp : ∀ V, 0 < l ⬝ᵥ XS x j V := fun V => hl _ (x_ne HH V.1 j V.2) fun p => xs_A HH GG V.1 j V.2 p
  have live : ∀ F : P ⊕ (Σ v, S v), ∃ v g, HS A s j F = fct (h j v) (fun i => A j (r v i)) (s v j) g ∧ ((∃ i, F = .inl (r v i) ∧ g = .inl (some i)) ∨ ∃ σ, F = .inr ⟨v, σ⟩ ∧ g = .inr σ) := by
    rintro (p | ⟨v, σ⟩)
    · obtain ⟨v, i, rfl⟩ := GG.cov p; exact ⟨v, .inl (some i), rfl, .inl ⟨i, rfl, rfl⟩⟩
    · exact ⟨v, .inr σ, rfl, .inr ⟨σ, rfl, rfl⟩⟩
  have off : ∀ (F : P ⊕ (Σ v, S v)) v u, HS A s j F ⬝ᵥ x v j u = 0 → ∃ g, HS A s j F = fct (h j v) (fun i => A j (r v i)) (s v j) g ∧ ((∃ i, F = .inl (r v i) ∧ g = .inl (some i)) ∨ ∃ σ, F = .inr ⟨v, σ⟩ ∧ g = .inr σ) := by
    rintro (p | ⟨v', σ⟩) v u e
    · obtain ⟨i, rfl, -⟩ := (HS_tab HH GG j (.inl p) ⟨v, u⟩).1 e
      exact ⟨.inl (some i), rfl, .inl ⟨i, rfl, rfl⟩⟩
    · obtain ⟨u0, q, -⟩ := (HS_tab HH GG j (.inr ⟨v', σ⟩) ⟨v, u⟩).1 e
      obtain rfl : v = v' := congrArg Sigma.fst q
      exact ⟨.inr σ, rfl, .inr ⟨σ, rfl, rfl⟩⟩
  have nz : ∀ F, ∃ V, 0 < HS A s j F ⬝ᵥ XS x j V := by
    intro F
    obtain ⟨v, g, e, -⟩ := live F
    obtain ⟨u, hu⟩ := (HH.pol v j).nz g
    exact ⟨⟨v, u⟩, by rw [e]; exact hu⟩
  refine ⟨HS_nn HH GG j, ⟨l, lp⟩, nz, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨v, u⟩ y hy
    by_cases e : h j v ⬝ᵥ x v j u = 0
    · refine top (HH.pol v j) e (fun u' hu' => ?_) (fun i q => hy (.inl (r v i)) q) fun σ q => hy (.inr ⟨v, σ⟩) q
      refine HH.uni v u u' ((HH.tab v j (.inl none) u).1 (by show (-h j v) ⬝ᵥ _ = 0; rw [neg_dotProduct, e, neg_zero])) fun i hi => ?_
      exact (HH.tab v j (.inl (some i)) u').1 (hu' i ((HH.tab v j (.inl (some i)) u).2 hi))
    · refine (HH.pol v j).kv u y ?_
      rintro ((_ | i) | σ) q
      · exfalso
        have q' : (-h j v) ⬝ᵥ x v j u = 0 := q
        rw [neg_dotProduct] at q'; exact e (by linarith)
      · exact hy (.inl (r v i)) q
      · exact hy (.inr ⟨v, σ⟩) q
  · intro F y hy
    obtain ⟨v, g, e, -⟩ := live F
    rw [e]
    exact (HH.pol v j).kf g y fun u hu => hy ⟨v, u⟩ (by rw [e]; exact hu)
  · intro V V' c hc
    have cp : 0 < c := by
      have := lp V'
      rw [hc, dotProduct_smul, smul_eq_mul] at this
      exact pos_of_mul_pos_left this (lp V).le
    obtain ⟨v, u⟩ := V; obtain ⟨v', u'⟩ := V'
    have hc' : x v' j u' = c • x v j u := hc
    by_cases e : v = v'
    · subst e; rw [(HH.pol v j).iv u u' c hc']
    · exfalso
      have h1 := (xs_far HH GG v' j u').2 v e
      rw [hc', dotProduct_smul, smul_eq_mul] at h1
      have := mul_nonneg cp.le (neg_nonneg.2 (x_h HH v j u)); linarith
  · intro F F' c hc
    obtain ⟨v, g, e, e'⟩ := live F
    obtain ⟨u, hu⟩ := fac_zero HH v j g
    obtain ⟨g', e1, e2⟩ := off F' v u (by rw [hc, smul_dotProduct, e, hu, smul_zero])
    have q := (HH.pol v j).jf g g' c (by rw [← e1, hc, e])
    subst q
    rcases e' with ⟨i, rfl, gi⟩ | ⟨σ, rfl, gi⟩ <;> rcases e2 with ⟨i', rfl, gi'⟩ | ⟨σ', rfl, gi'⟩ <;> rw [gi] at gi'
    · obtain rfl : i = i' := by simpa using gi'
      rfl
    · simp at gi'
    · simp at gi'
    · obtain rfl : σ = σ' := by simpa using gi'
      rfl
  · intro y hy
    by_cases hv : ∀ v, 0 ≤ h j v ⬝ᵥ y
    · obtain ⟨z, hz, e⟩ := GG.k1 j y (fun p => hy (.inl p)) hv
      choose d d0 hd using fun v => (HH.pol v j).comp (z v) (by
        rintro ((_ | i) | σ)
        · show 0 ≤ (-h j v) ⬝ᵥ z v; rw [neg_dotProduct, (hz v).1, neg_zero]
        · exact (hz v).2 i
        · exact HH.phi v j _ (hz v).1 (hz v).2 σ)
      refine ⟨fun q => d q.1 q.2, fun q => d0 q.1 q.2, ?_⟩
      rw [Fintype.sum_sigma, e]
      exact Finset.sum_congr rfl fun v _ => hd v
    · push Not at hv
      obtain ⟨v, hv⟩ := hv
      obtain ⟨d, d0, hd⟩ := (HH.pol v j).comp y (by
        rintro ((_ | i) | σ)
        · show 0 ≤ (-h j v) ⬝ᵥ y; rw [neg_dotProduct]; linarith
        · exact hy (.inl (r v i))
        · exact hy (.inr ⟨v, σ⟩))
      refine ⟨fun q => if e : q.1 = v then d (e ▸ q.2) else 0, fun q => ?_, ?_⟩
      · show 0 ≤ if e : q.1 = v then d (e ▸ q.2) else 0
        split_ifs with e
        exacts [d0 _, le_rfl]
      · rw [Fintype.sum_sigma, Finset.sum_eq_single v]
        · simp only [dite_true]
          exact hd
        · intro v' _ hne
          refine Finset.sum_eq_zero fun u _ => ?_
          simp only [dite_eq_right hne, zero_smul]
        · intro q; exact absurd (Finset.mem_univ v) q

omit HH GG in
/-- the lock of all hosts -/
def LkS (S' : C → Type) (Z' : ∀ v, Option I ⊕ S' v → U v → Prop) (x : ∀ v, K → U v → EV (D + 2)) : Prop := ∀ v (y : U v → EV (D + 2)) (t : S' v → EV (D + 2)), (∀ σ u, 0 ≤ t σ ⬝ᵥ y u ∧ (t σ ⬝ᵥ y u = 0 ↔ Z' v (.inr σ) u)) →
    ∃ (j : K) (Ψ : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (c : U v → ℝ), ∀ u, 0 < c u ∧ y u = c u • Ψ (x v j u)

/-- EVERY REALIZATION is an image of one state -/
theorem realS [Nonempty K] (LK : LkS S Z x) (y : (Σ v, U v) → (EV (D + 2))) (t : P ⊕ (Σ v, S v) → (EV (D + 2))) (H : ∀ F V, 0 ≤ t F ⬝ᵥ y V ∧ (t F ⬝ᵥ y V = 0 ↔ TS r Z F V)) : ∃ j, Eqv (XS x j) y := by
  classical
  let j00 : K := Classical.arbitrary K
  have T2 : ∀ v (σ : S v) (u : U v), TS r Z (.inr ⟨v, σ⟩) ⟨v, u⟩ ↔ Z v (.inr σ) u := fun v σ u =>
    ⟨by rintro ⟨u0, q, hu⟩
        obtain rfl : u = u0 := by simpa using q
        exact hu, fun hu => ⟨u, rfl, hu⟩⟩
  choose J Ψ c hc using fun v => LK v (fun u => y ⟨v, u⟩) (fun σ => t (.inr ⟨v, σ⟩)) fun σ u => ⟨(H _ _).1, (H _ _).2.trans (T2 v σ u)⟩
  have T1 : ∀ v (i : I) (u : U v), TS r Z (.inl (r v i)) ⟨v, u⟩ ↔ Z v (.inl (some i)) u := fun v i u =>
    (HS_tab HH GG j00 (.inl (r v i)) ⟨v, u⟩).symm.trans (HH.tab v j00 (.inl (some i)) u)
  have sec : ∀ v i, ∃ a : ℝ, 0 < a ∧ ∀ z, t (.inl (r v i)) ⬝ᵥ Ψ v z = a * (A (J v) (r v i) ⬝ᵥ z) := fun v i =>
    second1 (HH.pol v (J v)) (Zi := fun i u => Z v (.inl (some i)) u) (fun i u => HH.tab v (J v) (.inl (some i)) u) (hc v) fun u => ⟨(H _ _).1, (H _ _).2.trans (T1 v i u)⟩
  -- two different names are not on one ray
  have ray : ∀ V V' (k : ℝ), y V' = k • y V → V = V' := by
    intro V V' k hk
    have p := glueS HH GG j00
    obtain ⟨a, ha⟩ := p.kv V (XS x j00 V') fun F hF => by
      have h1 := (H F V).2.2 ((HS_tab HH GG j00 F V).1 hF)
      exact (HS_tab HH GG j00 F V').2 ((H F V').2.1 (by rw [hk, dotProduct_smul, h1, smul_zero]))
    exact (p.iv V V' a ha).symm
  have step : ∀ v v', adj v v' → J v = J v' ∧ ∃ a : ℝ, 0 < a ∧ ∀ z, Ψ v z = a • Ψ v' z := by
    intro v v' e
    rcases GG.frame v v' e (J v) (J v') ((Ψ v).trans (Ψ v').symm) (by
      intro i i' q
      obtain ⟨a, a0, ha⟩ := sec v i
      obtain ⟨b, b0, hb⟩ := sec v' i'
      refine ⟨a / b, div_pos a0 b0, fun z => ?_⟩
      have h1 := hb ((Ψ v').symm (Ψ v z))
      rw [LinearEquiv.apply_symm_apply, ← q, ha] at h1
      show A (J v') (r v i) ⬝ᵥ (Ψ v').symm (Ψ v z) = _
      rw [div_mul_eq_mul_div, h1, mul_div_cancel_left₀ _ b0.ne']) with ⟨e1, a, a0, ha⟩ | ⟨u, u', k, hk⟩
    · refine ⟨e1, a, a0, fun z => ?_⟩
      have h1 : (Ψ v').symm (Ψ v z) = a • z := ha z
      rw [LinearEquiv.symm_apply_eq] at h1
      rw [h1, map_smul]
    · exfalso
      have h1 : (Ψ v').symm (Ψ v (x v (J v) u)) = k • x v' (J v') u' := hk
      rw [LinearEquiv.symm_apply_eq, map_smul] at h1
      have h2 : y ⟨v', u'⟩ = c v' u' • Ψ v' (x v' (J v') u') := (hc v' u').2
      have h3 : y ⟨v, u⟩ = c v u • Ψ v (x v (J v) u) := (hc v u).2
      have := ray ⟨v', u'⟩ ⟨v, u⟩ (c v u * k * (c v' u')⁻¹) (by rw [h3, h1, h2, smul_smul, smul_smul, inv_mul_cancel_right₀ (hc v' u').1.ne'])
      exact GG.irr v v' e (congrArg Sigma.fst this).symm
  obtain ⟨v0, -, -⟩ := GG.edge
  have all : ∀ v, J v0 = J v ∧ ∃ a : ℝ, 0 < a ∧ ∀ z, Ψ v0 z = a • Ψ v z := by
    intro v
    induction GG.con v0 v with
    | refl => exact ⟨rfl, 1, one_pos, fun z => (one_smul _ _).symm⟩
    | tail _ e ih =>
      obtain ⟨e1, a, a0, ha⟩ := ih
      obtain ⟨e2, b, b0, hb⟩ := step _ _ e
      exact ⟨e1.trans e2, a * b, mul_pos a0 b0, fun z => by rw [ha, hb, smul_smul]⟩
  choose e1 a a0 ha using all
  refine ⟨J v0, Ψ v0, fun q => (a q.1)⁻¹ * c q.1 q.2, ?_⟩
  rintro ⟨v, u⟩
  refine ⟨mul_pos (inv_pos.2 (a0 v)) (hc v u).1, ?_⟩
  show y ⟨v, u⟩ = ((a v)⁻¹ * c v u) • Ψ v0 (x v (J v0) u)
  rw [(hc v u).2, ha v, smul_smul, e1 v]
  congr 1
  field_simp [(a0 v).ne']

/-- different states are not equivalent -/
theorem distS {j j' : K} (e : Eqv (XS x j) (XS x j')) : j = j' := by
  obtain ⟨Θ, c, hc⟩ := e
  obtain ⟨v, v', e⟩ := GG.edge
  rcases GG.frame v v' e j j' Θ fun i _ _ => second1 (HH.pol v j) (Zi := fun i u => Z v (.inl (some i)) u) (fun i u => HH.tab v j (.inl (some i)) u) (i := i) (Ψ := Θ) (c := fun u => c ⟨v, u⟩) (y := fun u => x v j' u) (fun u => hc ⟨v, u⟩) fun u =>
    ⟨(HH.pol v j').nn (.inl (some i)) u, HH.tab v j' (.inl (some i)) u⟩ with ⟨h, -⟩ | ⟨u, u', k, hk⟩
  · exact h
  · exfalso
    have h1 : x v j' u = c ⟨v, u⟩ • Θ (x v j u) := (hc ⟨v, u⟩).2
    have := (glueS HH GG j').iv ⟨v', u'⟩ ⟨v, u⟩ (c ⟨v, u⟩ * k) (by show x v j' u = _ • x v' j' u'; rw [h1, hk, smul_smul])
    exact GG.irr v v' e (congrArg Sigma.fst this)

/-- THE END FORM: polytopes w j with one lattice; each realization of the lattice is equivalent to exactly one w j -/
theorem glue_endS [Nonempty K] (LK : LkS S Z x) (T : Eh (D + 1) ≃ₗ[ℝ] EV (D + 2)) (w : K → (Σ v, U v) → Fin (D + 1) → ℝ) (c : K → (Σ v, U v) → ℝ) (hT : ∀ j V, 0 < c j V ∧ T (hom (w j) V) = c j V • XS x j V) :
    (∀ j, PU6.IsPolytope (w j)) ∧ (∀ j j', PU6.IsCombIso (w j) (w j') (Equiv.refl _)) ∧ ∀ j (W : (Σ v, U v) → Fin (D + 1) → ℝ), PU6.IsCombIso (w j) W (Equiv.refl _) → ∃! j', PU6.IsProjIso (w j') W (Equiv.refl _) := by
  classical
  have p := fun j => (glueS HH GG j).dc
  have CC : ∀ j, Cht (XS x j) (w j) := fun j => ⟨T, c j, hT j⟩
  have rf : ∀ {ι : Type} (Z : Set ι), (Equiv.refl ι) '' Z = Z := fun Z => by simp
  have fs : ∀ j j' Z, PU6.IsFace (w j) Z → PU6.IsFace (w j') Z := fun j j' Z q => ((CC j').face Z).2
    ((p j).same (p j') (fun g V => (HS_tab HH GG j' g V).trans (HS_tab HH GG j g V).symm) Z (((CC j).face Z).1 q))
  have br : ∀ j (W : (Σ v, U v) → Fin (D + 1) → ℝ), PU6.IsProjIso (w j) W (Equiv.refl _) ↔ Eqv (XS x j) (fun V => T (hom W V)) := fun j W =>
    (CC j).proj (show Cht (fun V => T (hom W V)) (W ∘ Equiv.refl _) from ⟨T, fun _ => 1, fun V => ⟨one_pos, (one_smul ℝ _).symm⟩⟩)
  refine ⟨fun j => (p j).poly (CC j), fun j j' Z => by rw [rf]; exact ⟨fs j j' Z, fs j' j Z⟩, fun j W hW => ?_⟩
  have par : ∀ g, ∃ t : EV (D + 2), ∀ V, 0 ≤ t ⬝ᵥ T (hom W V) ∧ (t ⬝ᵥ T (hom W V) = 0 ↔ TS r Z g V) := by
    intro g
    obtain ⟨φ, h1, h2⟩ := (face_iff W _).1 ((hW _).1 (((CC j).face {V | HS A s j g ⬝ᵥ XS x j V = 0}).2 ⟨HS A s j g, (p j).nn g, rfl⟩))
    obtain ⟨z, hz⟩ := PT4.Du.rep' T φ
    refine ⟨z, fun V => ⟨by rw [← hz]; exact h1 V, ?_⟩⟩
    rw [← hz, ← HS_tab HH GG j]
    have := Set.ext_iff.1 h2 V
    rw [rf] at this
    exact this.symm
  choose t ht using par
  obtain ⟨j', hj'⟩ := realS HH GG LK _ t ht
  refine ⟨j', (br j' W).2 hj', fun j'' e' => ?_⟩
  obtain ⟨g, m, hm⟩ := (br j'' W).1 e'
  obtain ⟨g', m', hm'⟩ := hj'
  refine distS HH GG ⟨g.trans g'.symm, fun V => (m' V)⁻¹ * m V, fun V => ⟨mul_pos (inv_pos.2 (hm' V).1) (hm V).1, ?_⟩⟩
  have h1 : g' (XS x j' V) = (m' V)⁻¹ • T (hom W V) := by rw [show T (hom W V) = _ from (hm' V).2, smul_smul, inv_mul_cancel₀ (hm' V).1.ne', one_smul]
  show XS x j' V = _ • g'.symm (g (XS x j'' V))
  rw [← map_smul, LinearEquiv.eq_symm_apply, h1, show T (hom W V) = _ from (hm V).2, smul_smul]

end

end PT4.Syd
