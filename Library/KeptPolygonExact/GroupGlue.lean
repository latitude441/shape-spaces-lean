/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.KeptPolygonExact.Cutcone
public import Library.SymmetryExactAnyDim.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: a part of the proofs of Lemmas 3.6 and 3.7. Written from the Lean proof.

For one point y the glueing of the hosts to the cut cone gives a cone with both descriptions, by its vertices and by its facet forms (glue_polK). The table of the zeros does not depend on y (HF_tabK). Take a realization of this table. The rigid part of the host at a vertex v gives a point J(v) of S and a linear bijection Psi(v). At an edge the frame lemma gives one of two cases: the two points are equal and the two bijections agree up to a positive factor, or they differ by the reflection that belongs to the edge. In the second case a vertex of the host at v and a vertex of the host at the other end are on one ray, and this does not happen for two names of one polytope. The graph of the special vertices is connected. So all points J(v) are one point y, and all Psi(v) agree up to positive factors. A marked vertex is determined by the facets on it. So the realization is projectively equivalent to the polytope for y (realK). The same argument for the polytope of a point y' gives y' = y (distK).

=== STATEMENTS
* glue_polK : For data with marked vertices and with a frame lemma of two cases the glued list of vectors and the glued list of forms are the vertices and the facet forms of the cone over one polytope, for each point of S.
* realK : For such data each realization of the glued polytope is projectively equivalent, with names, to the glued polytope for some point of S.
* distK : For such data the glued polytopes for two different points of S are not projectively equivalent with names.
-/

/-! # Kept polygon exact: group glue

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

set_option linter.unusedSectionVars false

namespace PT4.Kg

open PT4.Dm PT4.Jc PT4Fin

open PT4.Du (Dc Eqv Cht)

open PT4.Sm2

section

variable {D : ℕ} {K P C B : Type} [Fintype P] [Fintype C] [Fintype B] {I : C → Type} [∀ v, Fintype (I v)] {U S : C → Type} [∀ v, Fintype (U v)] [∀ v, Fintype (S v)]

/-- the data for the glue, with a second case in the frame lemma -/
structure GeoK (A : K → P → EV (D + 2)) (h : K → C → EV (D + 2)) (f : K → B → EV (D + 2)) (r : ∀ v, I v → P) (Zf : P → B → Prop) (adj : C → C → Prop) (x : ∀ v, K → U v → EV (D + 2)) : Prop where
  base : ∀ j, GeoJ (fun _ : Unit => A j) (fun _ => h j) (fun _ => f j) r Zf adj
  frame : ∀ v v', adj v v' → ∀ j j' (Θ : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)), (∀ i i', r v i = r v' i' → ∃ c : ℝ, 0 < c ∧ ∀ y, A j' (r v i) ⬝ᵥ Θ y = c * (A j (r v i) ⬝ᵥ y)) →
    (j = j' ∧ ∃ c : ℝ, 0 < c ∧ ∀ y, Θ y = c • y) ∨ ∃ (u : U v) (u' : U v') (c : ℝ), Θ (x v j u) = c • x v' j' u'
  irr : ∀ v v', adj v v' → v ≠ v'

variable {A : K → P → EV (D + 2)} {h : K → C → EV (D + 2)} {f : K → B → EV (D + 2)} {r : ∀ v, I v → P} {Zf : P → B → Prop} {adj : C → C → Prop}
  {x : ∀ v, K → U v → EV (D + 2)} {s : ∀ v, K → S v → EV (D + 2)} {Z : ∀ v, Option (I v) ⊕ S v → U v → Prop}

variable (HH : HstJ A h r x s Z) (GG : GeoK A h f r Zf adj x)

include HH in
theorem hst1 (j : K) : HstJ (fun _ : Unit => A j) (fun _ => h j) r (fun v _ => x v j) (fun v _ => s v j) Z := ⟨fun v _ => HH.pol v j, fun v _ => HH.tab v j, fun v _ => HH.phi v j, HH.uni⟩

theorem XV1 (j : K) (V) : XV (fun _ : Unit => f j) (fun v _ => x v j) () V = XV f x j V := by rcases V with b | q <;> rfl

theorem HF1 (j : K) (F) : HF (fun _ : Unit => A j) (fun v _ => s v j) () F = HF A s j F := by rcases F with b | q <;> rfl

include HH GG

/-- the double description -/
theorem glue_polK (j : K) : Pol (XV f x j) (HF A s j) := by
  have := glue_polJ (hst1 HH j) (GG.base j) ()
  rwa [show XV (fun _ : Unit => f j) (fun v _ => x v j) () = XV f x j from funext (XV1 j), show HF (fun _ : Unit => A j) (fun v _ => s v j) () = HF A s j from funext (HF1 j)] at this

theorem HF_tabK (j F V) : HF A s j F ⬝ᵥ XV f x j V = 0 ↔ Tb r Zf Z F V := by
  have := HF_tab (hst1 HH j) (GG.base j) () F V
  rwa [XV1, HF1] at this

/-- EVERY REALIZATION is an image of one state -/
theorem realK [Nonempty K] (LK : ∀ v (y : U v → EV (D + 2)) (t : S v → EV (D + 2)), (∀ σ u, 0 ≤ t σ ⬝ᵥ y u ∧ (t σ ⬝ᵥ y u = 0 ↔ Z v (.inr σ) u)) →
    ∃ (j : K) (Ψ : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (c : U v → ℝ), ∀ u, 0 < c u ∧ y u = c u • Ψ (x v j u)) (y : B ⊕ (Σ v, U v) → EV (D + 2)) (t : P ⊕ (Σ v, S v) → EV (D + 2))
    (H : ∀ F V, 0 ≤ t F ⬝ᵥ y V ∧ (t F ⬝ᵥ y V = 0 ↔ Tb r Zf Z F V)) : ∃ j, Eqv (XV f x j) y := by
  classical
  let j00 : K := Classical.arbitrary K
  have T2 : ∀ v (σ : S v) (u : U v), Tb r Zf Z (.inr ⟨v, σ⟩) (.inr ⟨v, u⟩) ↔ Z v (.inr σ) u := fun v σ u =>
    ⟨by rintro ⟨u0, q, hu⟩
        obtain rfl : u = u0 := by simpa using q
        exact hu, fun hu => ⟨u, rfl, hu⟩⟩
  choose J Ψ c hc using fun v => LK v (fun u => y (.inr ⟨v, u⟩)) (fun σ => t (.inr ⟨v, σ⟩)) fun σ u => ⟨(H _ _).1, (H _ _).2.trans (T2 v σ u)⟩
  have T1 : ∀ v (i : I v) (u : U v), Tb r Zf Z (.inl (r v i)) (.inr ⟨v, u⟩) ↔ Z v (.inl (some i)) u := fun v i u =>
    (HF_tabK HH GG (J v) (.inl (r v i)) (.inr ⟨v, u⟩)).symm.trans (HH.tab v (J v) (.inl (some i)) u)
  have sec : ∀ v i, ∃ a : ℝ, 0 < a ∧ ∀ z, t (.inl (r v i)) ⬝ᵥ Ψ v z = a * (A (J v) (r v i) ⬝ᵥ z) := fun v i =>
    second1 (HH.pol v (J v)) (Zi := fun i u => Z v (.inl (some i)) u) (fun i u => HH.tab v (J v) (.inl (some i)) u) (hc v) fun u => ⟨(H _ _).1, (H _ _).2.trans (T1 v i u)⟩
  -- two different names are not on one ray
  have ray : ∀ V V' (k : ℝ), y V' = k • y V → V = V' := by
    intro V V' k hk
    have p := glue_polK HH GG j00
    obtain ⟨a, ha⟩ := p.kv V (XV f x j00 V') fun F hF => by
      have h1 := (H F V).2.2 ((HF_tabK HH GG j00 F V).1 hF)
      exact (HF_tabK HH GG j00 F V').2 ((H F V').2.1 (by rw [hk, dotProduct_smul, h1, smul_zero]))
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
      have h2 : y (.inr ⟨v', u'⟩) = c v' u' • Ψ v' (x v' (J v') u') := (hc v' u').2
      have h3 : y (.inr ⟨v, u⟩) = c v u • Ψ v (x v (J v) u) := (hc v u).2
      have := ray (.inr ⟨v', u'⟩) (.inr ⟨v, u⟩) (c v u * k * (c v' u')⁻¹) (by rw [h3, h1, h2, smul_smul, smul_smul, inv_mul_cancel_right₀ (hc v' u').1.ne'])
      exact GG.irr v v' e (congrArg Sigma.fst (Sum.inr.inj this)).symm
  obtain ⟨v0, -, -⟩ := (GG.base j00).edge
  have all : ∀ v, J v0 = J v ∧ ∃ a : ℝ, 0 < a ∧ ∀ z, Ψ v0 z = a • Ψ v z := by
    intro v
    induction (GG.base j00).con v0 v with
    | refl => exact ⟨rfl, 1, one_pos, fun z => (one_smul _ _).symm⟩
    | tail _ e ih =>
      obtain ⟨e1, a, a0, ha⟩ := ih
      obtain ⟨e2, b, b0, hb⟩ := step _ _ e
      exact ⟨e1.trans e2, a * b, mul_pos a0 b0, fun z => by rw [ha, hb, smul_smul]⟩
  have sec' : ∀ v i, ∃ a : ℝ, 0 < a ∧ ∀ z, t (.inl (r v i)) ⬝ᵥ Ψ v0 z = a * (A (J v0) (r v i) ⬝ᵥ z) := by
    intro v i
    obtain ⟨e1, a, a0, ha⟩ := all v
    obtain ⟨b, b0, hb⟩ := sec v i
    exact ⟨a * b, mul_pos a0 b0, fun z => by rw [ha, dotProduct_smul, smul_eq_mul, hb, e1, mul_assoc]⟩
  have hb : ∀ b, ∃ a : ℝ, 0 < a ∧ y (.inl b) = a • Ψ v0 (f (J v0) b) := by
    intro b
    set z := (Ψ v0).symm (y (.inl b)) with hz
    have yz : y (.inl b) = Ψ v0 z := by rw [hz, LinearEquiv.apply_symm_apply]
    obtain ⟨a, ha⟩ := (GG.base (J v0)).fk () b z fun v i q => by
      obtain ⟨m, m0, hm⟩ := sec' v i
      have h1 := (H (.inl (r v i)) (.inl b)).2.2 q
      rw [yz, hm] at h1
      exact (mul_eq_zero.1 h1).resolve_left m0.ne'
    refine ⟨a, ?_, by rw [yz, ha, map_smul]⟩
    obtain ⟨v, i, q⟩ := (GG.base (J v0)).f0 b
    obtain ⟨m, m0, hm⟩ := sec' v i
    have h1 : 0 < t (.inl (r v i)) ⬝ᵥ y (.inl b) := lt_of_le_of_ne (H _ _).1 fun e => q ((H (.inl (r v i)) (.inl b)).2.1 e.symm)
    rw [yz, hm, ha, dotProduct_smul, smul_eq_mul] at h1
    exact pos_of_mul_pos_left (pos_of_mul_pos_right h1 m0.le) ((GG.base (J v0)).fn () _ _).1
  choose d d0 hd using hb
  choose e1 a a0 ha using all
  refine ⟨J v0, Ψ v0, Sum.elim d fun q => (a q.1)⁻¹ * c q.1 q.2, ?_⟩
  rintro (b | ⟨v, u⟩)
  · exact ⟨d0 b, hd b⟩
  · refine ⟨mul_pos (inv_pos.2 (a0 v)) (hc v u).1, ?_⟩
    show y (.inr ⟨v, u⟩) = ((a v)⁻¹ * c v u) • Ψ v0 (x v (J v0) u)
    rw [(hc v u).2, ha, smul_smul, e1 v]
    congr 1
    field_simp [(a0 v).ne']

/-- different states are not equivalent -/
theorem distK {j j' : K} (e : Eqv (XV f x j) (XV f x j')) : j = j' := by
  obtain ⟨Θ, c, hc⟩ := e
  obtain ⟨v, v', e⟩ := (GG.base j).edge
  rcases GG.frame v v' e j j' Θ fun i _ _ => second1 (HH.pol v j) (Zi := fun i u => Z v (.inl (some i)) u) (fun i u => HH.tab v j (.inl (some i)) u) (i := i) (Ψ := Θ) (c := fun u => c (.inr ⟨v, u⟩)) (y := fun u => x v j' u) (fun u => hc (.inr ⟨v, u⟩)) fun u =>
    ⟨(HH.pol v j').nn (.inl (some i)) u, HH.tab v j' (.inl (some i)) u⟩ with ⟨h, -⟩ | ⟨u, u', k, hk⟩
  · exact h
  · exfalso
    have h1 : x v j' u = c (.inr ⟨v, u⟩) • Θ (x v j u) := (hc (.inr ⟨v, u⟩)).2
    have := (glue_polK HH GG j').iv (.inr ⟨v', u'⟩) (.inr ⟨v, u⟩) (c (.inr ⟨v, u⟩) * k) (by show x v j' u = _ • x v' j' u'; rw [h1, hk, smul_smul])
    exact GG.irr v v' e (congrArg Sigma.fst (Sum.inr.inj this))

end

end PT4.Kg
