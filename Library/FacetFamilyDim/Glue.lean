/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Real
public import Library.FacetFamilyDim.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The glueing theorem with fields and with the formula of the vertices, in every dimension.
As in the sources; the chart has explicit coordinates, so the vertices are (l x)^-1 x_k with one fixed l.

Notes on the statements. Every realization w (any names, no nearness). The locks of the hosts are the hypothesis LK. No cited theorem.

=== STATEMENTS
* real_coreL, glue_full : The glueing theorem with fields and with a formula for the vertices, every dimension: the glued polytopes Q_j have one type, each realization has exactly one state j, the marked facet is F_j in every realization of the state j, the state is over each field that holds the coordinates, and the vertices are quotients in one chart for all states (`real_coreL`, `glue_full`). The locks of the hosts are a hypothesis here.
* ptsC : Points for the rays in ONE given chart, with the formula
-/

/-! # Facet family dim: glue

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Fdm

open PT4.Dm

open PT4Fin PT4.Sm2

open PT4.Du (Dc Eqv Cht)

/-- a chart with explicit coordinates -/
theorem chartF {d : ℕ} (l : EV (d + 1)) (l0 : l ≠ 0) : ∃ (T : Eh d ≃ₗ[ℝ] EV (d + 1)) (i0 : Fin (d + 1)), ∀ y, T.symm y = (l ⬝ᵥ y, fun k => y (i0.succAbove k)) := by
  obtain ⟨i0, hi⟩ : ∃ i, l i ≠ 0 := by by_contra k; push Not at k; exact l0 (funext k)
  let φ : EV (d + 1) →ₗ[ℝ] Eh d := LinearMap.prod (vd l) (LinearMap.pi fun k => LinearMap.proj (i0.succAbove k))
  have hφ : ∀ y, φ y = (l ⬝ᵥ y, fun k => y (i0.succAbove k)) := fun y => rfl
  have inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    rw [hφ] at hy
    have h1 : l ⬝ᵥ y = 0 := congrArg Prod.fst hy
    have h2 : ∀ k, y (i0.succAbove k) = 0 := fun k => congrFun (congrArg Prod.snd hy) k
    have h3 : l ⬝ᵥ y = l i0 * y i0 := by
      show ∑ i, l i * y i = _
      rw [Fin.sum_univ_succAbove _ i0, Finset.sum_eq_zero fun k _ => by rw [h2, mul_zero], add_zero]
    have h4 : y i0 = 0 := (mul_eq_zero.1 (h3.symm.trans h1)).resolve_left hi
    funext i
    by_cases e : i = i0
    · rw [e]; exact h4
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq e; exact h2 k
  let Φ := LinearMap.linearEquivOfInjective φ inj (by rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun, Module.finrank_fin_fun, add_comm])
  exact ⟨Φ.symm, i0, fun y => by rw [LinearEquiv.symm_symm]; exact hφ y⟩

/-- a fixed rational chart -/
theorem chart0 (d : ℕ) : ∃ T : Eh d ≃ₗ[ℝ] EV (d + 1), ∀ (w : Fin d → ℝ) (a : Fin (d + 1)), T (1, w) a = 1 ∨ ∃ m, T (1, w) a = w m := by
  obtain ⟨T, i0, hT⟩ := chartF (d := d) (Pi.single 0 1) (by intro h; have := congrFun h 0; simp at this)
  refine ⟨T, fun w a => ?_⟩
  have h := hT (T (1, w))
  rw [LinearEquiv.symm_apply_apply] at h
  have h1 : (1 : ℝ) = T (1, w) 0 := by have := congrArg Prod.fst h; rwa [single_dotProduct, one_mul] at this
  have h2 : ∀ k, w k = T (1, w) (i0.succAbove k) := fun k => congrFun (congrArg Prod.snd h) k
  by_cases e : a = i0
  · by_cases e0 : a = 0
    · left; rw [e0]; exact h1.symm
    · exfalso
      have h3 : ∀ y : EV (d + 1), y 0 = 0 → (∀ k, y (i0.succAbove k) = 0) → y = 0 := fun y a1 a2 => by
        have : T.symm y = 0 := by rw [hT, single_dotProduct, one_mul, a1]; exact Prod.ext rfl (funext a2)
        rwa [LinearEquiv.map_eq_zero_iff] at this
      have := congrFun (h3 (Pi.single i0 1) (by rw [← e]; exact Pi.single_eq_of_ne (Ne.symm e0) 1) fun k => Pi.single_eq_of_ne (Fin.succAbove_ne _ _) 1) i0
      simp at this
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq e; right; exact ⟨k, (h2 k).symm⟩

/-- points for the rays in ONE given chart, with the formula -/
theorem ptsC {d : ℕ} {l : EV (d + 1)} {T : Eh d ≃ₗ[ℝ] EV (d + 1)} {i0 : Fin (d + 1)} (hT' : ∀ y, T.symm y = (l ⬝ᵥ y, fun k => y (i0.succAbove k))) {ι : Type} {x : ι → EV (d + 1)} (hl : ∀ i, 0 < l ⬝ᵥ x i) :
    ∃ (v : ι → Fin d → ℝ) (c : ι → ℝ), (∀ i, 0 < c i ∧ T (hom v i) = c i • x i) ∧ ∀ i k, v i k = (l ⬝ᵥ x i)⁻¹ * x i (i0.succAbove k) := by
  refine ⟨fun i => (l ⬝ᵥ x i)⁻¹ • (T.symm (x i)).2, fun i => (l ⬝ᵥ x i)⁻¹, fun i => ⟨inv_pos.2 (hl i), ?_⟩, fun i k => by show (l ⬝ᵥ x i)⁻¹ * (T.symm (x i)).2 k = _; rw [hT']⟩
  have e : hom (fun i => (l ⬝ᵥ x i)⁻¹ • (T.symm (x i)).2) i = (l ⬝ᵥ x i)⁻¹ • T.symm (x i) := by
    apply Prod.ext
    · show (1 : ℝ) = (l ⬝ᵥ x i)⁻¹ * (T.symm (x i)).1
      rw [hT', inv_mul_cancel₀ (hl i).ne']
    · rfl
  rw [e, map_smul, LinearEquiv.apply_symm_apply]

section

variable {D : ℕ} {K : Type} {P G B I : Type} [Fintype P] [Fintype G] [Fintype B] [Fintype I] {U S : G → Type} [∀ v, Fintype (U v)] [∀ v, Fintype (S v)]
  {A : K → P → EV (D + 2)} {h : K → G → EV (D + 2)} {f : K → B → EV (D + 2)} {r : G → I → P} {p0 : P} {Zf : P → B → Prop} {adj : G → G → Prop}
  {x : ∀ v, K → U v → EV (D + 2)} {s : ∀ v, K → S v → EV (D + 2)} {Z : ∀ v, Option I ⊕ S v → U v → Prop} (HH : Hst A h r x s Z) (GG : Geo A h f r p0 Zf adj)

include HH GG

/-- EVERY REALIZATION is an image of one J_j, and the state j is over each field that holds the coordinates -/
theorem real_coreL {ov : K → Subfield ℝ → Prop} (LK : ∀ v (y : U v → EV (D + 2)) (t : S v → EV (D + 2)), (∀ σ u, 0 ≤ t σ ⬝ᵥ y u ∧ (t σ ⬝ᵥ y u = 0 ↔ Z v (.inr σ) u)) →
    ∃ (j : K) (Ψ : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (c : U v → ℝ), (∀ u, 0 < c u ∧ y u = c u • Ψ (x v j u)) ∧ ∀ L : Subfield ℝ, (∀ u a, y u a ∈ L) → ov j L) (y : B ⊕ (Σ v, U v) → EV (D + 2)) (t : P ⊕ (Σ v, S v) → EV (D + 2)) (H : ∀ F V, 0 ≤ t F ⬝ᵥ y V ∧ (t F ⬝ᵥ y V = 0 ↔ Tb r Zf Z F V)) : ∃ j, Eqv (XV f x j) y ∧ ∀ L : Subfield ℝ, (∀ V a, y V a ∈ L) → ov j L := by
  classical
  have T2 : ∀ v (σ : S v) (u : U v), Tb r Zf Z (.inr ⟨v, σ⟩) (.inr ⟨v, u⟩) ↔ Z v (.inr σ) u := fun v σ u =>
    ⟨by rintro ⟨u0, q, hu⟩
        obtain rfl : u = u0 := by simpa using q
        exact hu, fun hu => ⟨u, rfl, hu⟩⟩
  choose J Ψ c hc hL using fun v => LK v (fun u => y (.inr ⟨v, u⟩)) (fun σ => t (.inr ⟨v, σ⟩)) fun σ u => ⟨(H _ _).1, (H _ _).2.trans (T2 v σ u)⟩
  have T1 : ∀ v (i : I) (u : U v), Tb r Zf Z (.inl (r v i)) (.inr ⟨v, u⟩) ↔ Z v (.inl (some i)) u := fun v i u =>
    (HF_tab HH GG (J v) (.inl (r v i)) (.inr ⟨v, u⟩)).symm.trans (HH.tab v (J v) (.inl (some i)) u)
  have sec : ∀ v i, ∃ a : ℝ, 0 < a ∧ ∀ z, t (.inl (r v i)) ⬝ᵥ Ψ v z = a * (A (J v) (r v i) ⬝ᵥ z) := fun v i =>
    second1 (HH.pol v (J v)) (Zi := fun i u => Z v (.inl (some i)) u) (fun i u => HH.tab v (J v) (.inl (some i)) u) (hc v) fun u => ⟨(H _ _).1, (H _ _).2.trans (T1 v i u)⟩
  -- one state, one frame
  have step : ∀ v v', adj v v' → J v = J v' ∧ ∃ a : ℝ, 0 < a ∧ ∀ z, Ψ v z = a • Ψ v' z := by
    intro v v' e
    obtain ⟨e1, a, a0, ha⟩ := GG.frame v v' e (J v) (J v') ((Ψ v).trans (Ψ v').symm) (by
      intro i i' q
      obtain ⟨a, a0, ha⟩ := sec v i
      obtain ⟨b, b0, hb⟩ := sec v' i'
      refine ⟨a / b, div_pos a0 b0, fun z => ?_⟩
      have h1 := hb ((Ψ v').symm (Ψ v z))
      rw [LinearEquiv.apply_symm_apply, ← q, ha] at h1
      show A (J v') (r v i) ⬝ᵥ (Ψ v').symm (Ψ v z) = _
      rw [div_mul_eq_mul_div, h1, mul_div_cancel_left₀ _ b0.ne'])
    refine ⟨e1, a, a0, fun z => ?_⟩
    have h1 : (Ψ v').symm (Ψ v z) = a • z := ha z
    rw [LinearEquiv.symm_apply_eq] at h1
    rw [h1, map_smul]
  obtain ⟨v0, -, -⟩ := GG.edge
  have all : ∀ v, J v0 = J v ∧ ∃ a : ℝ, 0 < a ∧ ∀ z, Ψ v0 z = a • Ψ v z := by
    intro v
    induction GG.con v0 v with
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
    obtain ⟨a, ha⟩ := GG.fk (J v0) b z fun v i q => by
      obtain ⟨m, m0, hm⟩ := sec' v i
      have h1 := (H (.inl (r v i)) (.inl b)).2.2 q
      rw [yz, hm] at h1
      exact (mul_eq_zero.1 h1).resolve_left m0.ne'
    refine ⟨a, ?_, by rw [yz, ha, map_smul]⟩
    obtain ⟨v, i, q⟩ := GG.f0 b
    obtain ⟨m, m0, hm⟩ := sec' v i
    have h1 : 0 < t (.inl (r v i)) ⬝ᵥ y (.inl b) := lt_of_le_of_ne (H _ _).1 fun e => q ((H (.inl (r v i)) (.inl b)).2.1 e.symm)
    rw [yz, hm, ha, dotProduct_smul, smul_eq_mul] at h1
    exact pos_of_mul_pos_left (pos_of_mul_pos_right h1 m0.le) (GG.fn _ _ _).1
  choose d d0 hd using hb
  choose e1 a a0 ha using all
  refine ⟨J v0, ⟨Ψ v0, Sum.elim d fun q => (a q.1)⁻¹ * c q.1 q.2, ?_⟩, fun L hy => hL v0 L fun u a => hy _ a⟩
  rintro (b | ⟨v, u⟩)
  · exact ⟨d0 b, hd b⟩
  · refine ⟨mul_pos (inv_pos.2 (a0 v)) (hc v u).1, ?_⟩
    show y (.inr ⟨v, u⟩) = ((a v)⁻¹ * c v u) • Ψ v0 (x v (J v0) u)
    rw [(hc v u).2, ha, smul_smul, e1 v]
    congr 1
    field_simp [(a0 v).ne']

/-- THE GLUEING THEOREM WITH FIELDS AND WITH THE FORMULA OF THE VERTICES -/
theorem glue_full [Nonempty K] {ov : K → Subfield ℝ → Prop} (LK : ∀ v (y : U v → EV (D + 2)) (t : S v → EV (D + 2)), (∀ σ u, 0 ≤ t σ ⬝ᵥ y u ∧ (t σ ⬝ᵥ y u = 0 ↔ Z v (.inr σ) u)) →
    ∃ (j : K) (Ψ : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (c : U v → ℝ), (∀ u, 0 < c u ∧ y u = c u • Ψ (x v j u)) ∧ ∀ L : Subfield ℝ, (∀ u a, y u a ∈ L) → ov j L)
    {l : EV (D + 2)} (hl : ∀ j y, y ≠ 0 → (∀ p, 0 ≤ A j p ⬝ᵥ y) → 0 < l ⬝ᵥ y) (lL : ∀ j L, ov j L → ∀ a, l a ∈ L) (fL : ∀ j L, ov j L → ∀ b a, f j b a ∈ L)
    (xL : ∀ j L, ov j L → ∀ v u, ∃ c : ℝ, 0 < c ∧ ∀ a, c * x v j u a ∈ L)
    (F : K → B → Fin D → ℝ) (ι : K → (ℝ × (Fin D → ℝ)) →ₗ[ℝ] EV (D + 2)) (ιi : ∀ j, Function.Injective (ι j)) (hι : ∀ j b, ι j (1, F j b) = f j b) {N : ℕ}
    (hN : ∃ v, N < Fintype.card B + Fintype.card (U v)) :
    ∃ (Q : K → (B ⊕ (Σ v, U v)) → Fin (D + 1) → ℝ) (i0 : Fin (D + 2)) (T1 : Eh (D + 1) ≃ₗ[ℝ] EV (D + 2)), N < Fintype.card (B ⊕ (Σ v, U v)) ∧
      (∀ y, PU6.IsPolytope (Q y)) ∧ (∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl _)) ∧ (∀ y y', PU6.IsProjIso (Q y) (Q y') (Equiv.refl _) ↔ y = y') ∧
      (∀ (y) (κ : Type) [Fintype κ] (w : κ → Fin (D + 1) → ℝ) (σ : (B ⊕ (Σ v, U v)) ≃ κ), PU6.IsCombIso (Q y) w σ → ∃! y', PU6.IsProjIso (Q y') w σ) ∧
      (∀ (y) (κ : Type) [Fintype κ] (w : κ → Fin (D + 1) → ℝ) (σ : (B ⊕ (Σ v, U v)) ≃ κ), PU6.IsCombIso (Q y) w σ → PU6.IsProjIso (Q y) w σ → Dm.FacetProj (F y) w (σ ∘ Sum.inl)) ∧
      (∀ (y) (L : Subfield ℝ), (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin (D + 1) → ℝ) (σ : (B ⊕ (Σ v, U v)) ≃ κ), PU6.IsPolytope w ∧ PU6.IsProjIso (Q y) w σ ∧ ∀ v l, w v l ∈ L) ↔ ov y L) ∧
      (∀ j V k, Q j V k = (l ⬝ᵥ XV f x j V)⁻¹ * XV f x j V (i0.succAbove k)) ∧
      ∀ j (κ : Type) (w : κ → Fin (D + 1) → ℝ) (σ : (B ⊕ (Σ v, U v)) ≃ κ), PU6.IsProjIso (Q j) w σ ↔ Eqv (XV f x j) (fun V => T1 (hom (w ∘ σ) V)) := by
  classical
  have p := glue_pol HH GG
  let j0 : K := Classical.arbitrary K
  obtain ⟨v1, -, -⟩ := GG.edge
  have fne : ∀ j b, f j b ≠ 0 := fun j b e => by have := GG.fh j v1 b; rw [e, dotProduct_zero] at this; exact lt_irrefl _ this
  have lp : ∀ j V, 0 < l ⬝ᵥ XV f x j V := fun j V => by
    refine hl j _ ?_ fun q => (p j).nn (.inl q) V
    rintro e0
    rcases V with b | q
    · exact fne j b e0
    · obtain ⟨m, hm⟩ := (HH.pol q.1 j).pos
      have := hm q.2; rw [show x q.1 j q.2 = 0 from e0, dotProduct_zero] at this; exact lt_irrefl _ this
  have l0 : l ≠ 0 := by
    rintro rfl
    have no : ∀ i : B ⊕ (Σ v, U v), False := fun i => by have := lp j0 i; rw [zero_dotProduct] at this; exact lt_irrefl _ this
    obtain ⟨v, hv⟩ := hN
    have e1 : Fintype.card B = 0 := Fintype.card_eq_zero_iff.2 ⟨fun b => no (.inl b)⟩
    have e2 : Fintype.card (U v) = 0 := Fintype.card_eq_zero_iff.2 ⟨fun u => no (.inr ⟨v, u⟩)⟩
    omega
  obtain ⟨T0, i00, hT0⟩ := chartF l l0
  choose Q c hT' hQv using fun j => ptsC hT0 (lp j)
  have pd := fun j => (p j).dc
  have CC : ∀ j, Cht (XV f x j) (Q j) := fun j => ⟨T0, c j, hT' j⟩
  have hQ : ∀ j, PU6.IsPolytope (Q j) := fun j => (pd j).poly (CC j)
  have c0 : ∀ j i, 0 < c j i := fun j i => (hT' j i).1
  let T : K → Eh (D + 1) ≃ₗ[ℝ] EV (D + 2) := fun _ => T0
  let i0 : K → Fin (D + 2) := fun _ => i00
  have hT : ∀ j i, T j (hom (Q j) i) = c j i • XV f x j i := fun j i => (hT' j i).2
  obtain ⟨T1, hT1⟩ := chart0 (D + 1)
  have rf : ∀ {ι : Type} (Z : Set ι), (Equiv.refl ι) '' Z = Z := fun Z => by simp
  have fs : ∀ j j' Z, PU6.IsFace (Q j) Z → PU6.IsFace (Q j') Z := fun j j' Z q => ((CC j').face Z).2
    ((pd j).same (pd j') (fun g V => (HF_tab HH GG j' g V).trans (HF_tab HH GG j g V).symm) Z (((CC j).face Z).1 q))
  -- names of a realization
  have br : ∀ j (κ : Type) (w : κ → Fin (D + 1) → ℝ) (σ : (B ⊕ (Σ v, U v)) ≃ κ), PU6.IsProjIso (Q j) w σ ↔ Eqv (XV f x j) (fun V => T1 (hom (w ∘ σ) V)) := fun j κ w σ =>
    (CC j).proj (show Cht (fun V => T1 (hom (w ∘ σ) V)) (w ∘ σ) from ⟨T1, fun _ => 1, fun V => ⟨one_pos, (one_smul ℝ _).symm⟩⟩)
  have eqt : ∀ {a b d : B ⊕ (Σ v, U v) → EV (D + 2)}, Eqv a d → Eqv b d → Eqv a b := by
    rintro a b d ⟨g, m, hm⟩ ⟨g', m', hm'⟩
    refine ⟨g.trans g'.symm, fun V => (m' V)⁻¹ * m V, fun V => ⟨mul_pos (inv_pos.2 (hm' V).1) (hm V).1, ?_⟩⟩
    have h1 : g' (b V) = (m' V)⁻¹ • d V := by rw [(hm' V).2, smul_smul, inv_mul_cancel₀ (hm' V).1.ne', one_smul]
    show b V = _ • g'.symm (g (a V))
    rw [← map_smul, LinearEquiv.eq_symm_apply, h1, (hm V).2, smul_smul]
  have uq : ∀ j j' (κ : Type) (w : κ → Fin (D + 1) → ℝ) (σ : (B ⊕ (Σ v, U v)) ≃ κ), PU6.IsProjIso (Q j) w σ → PU6.IsProjIso (Q j') w σ → j = j' := fun j j' κ w σ a b =>
    dist_core HH GG (eqt ((br j κ w σ).1 a) ((br j' κ w σ).1 b))
  refine ⟨Q, i00, T1, ?_, hQ, fun j j' Z => by rw [rf]; exact ⟨fs j j' Z, fs j' j Z⟩, ?_, ?_, ?_, ?_, hQv, br⟩
  · obtain ⟨v, hv⟩ := hN
    refine lt_of_lt_of_le hv ?_
    rw [Fintype.card_sum]
    exact Nat.add_le_add_left (Fintype.card_le_of_injective (fun u => (⟨v, u⟩ : Σ v, U v)) fun u u' e => by simpa using e) _
  · intro j j'
    constructor
    · intro e
      refine uq j j' _ (Q j') (Equiv.refl _) e ⟨LinearEquiv.refl ℝ _, fun _ => 1, fun i => ⟨one_pos, (one_smul ℝ _).symm⟩⟩
    · rintro rfl; exact ⟨LinearEquiv.refl ℝ _, fun _ => 1, fun i => ⟨one_pos, (one_smul ℝ _).symm⟩⟩
  · intro j κ _ w σ hσ
    have par : ∀ g, ∃ t : EV (D + 2), ∀ V, 0 ≤ t ⬝ᵥ T1 (hom (w ∘ σ) V) ∧ (t ⬝ᵥ T1 (hom (w ∘ σ) V) = 0 ↔ Tb r Zf Z g V) := by
      intro g
      obtain ⟨φ, h1, h2⟩ := (face_iff w _).1 ((hσ _).1 (((CC j).face {V | HF A s j g ⬝ᵥ XV f x j V = 0}).2 ⟨HF A s j g, (p j).nn g, rfl⟩))
      obtain ⟨z, hz⟩ := PT4.Du.rep' T1 φ
      refine ⟨z, fun V => ⟨by rw [← hz]; exact h1 (σ V), ?_⟩⟩
      rw [← hz, ← HF_tab HH GG j]
      have := Set.ext_iff.1 h2 (σ V)
      rw [σ.injective.mem_set_image] at this
      exact this.symm
    choose t ht using par
    obtain ⟨j', hj', -⟩ := real_coreL HH GG LK _ t ht
    have e := (br j' κ w σ).2 hj'
    exact ⟨j', e, fun j'' e' => uq _ _ κ w σ e' e⟩
  · intro j κ _ w σ hσ ⟨g, m, hg⟩
    refine ⟨σ.injective.comp Sum.inl_injective, ?_, g.toLinearMap ∘ₗ (T j).symm.toLinearMap ∘ₗ ι j, fun b => (c j (.inl b))⁻¹ * m (.inl b), g.injective.comp ((T j).symm.injective.comp (ιi j)), fun b => ⟨mul_pos (inv_pos.2 (c0 j _)) (hg _).1, ?_⟩⟩
    · rw [Set.range_comp]
      refine PT4.Lock.facet_iso hσ (((pd j).facets (CC j) _).2 ⟨.inl p0, ?_⟩)
      ext V
      show HF A s j (.inl p0) ⬝ᵥ XV f x j V = 0 ↔ V ∈ Set.range Sum.inl
      rw [HF_tab HH GG j]
      rcases V with b | ⟨v, u⟩
      · exact iff_of_true (GG.z0 b) ⟨b, rfl⟩
      · refine iff_of_false ?_ (by rintro ⟨b, e⟩; exact Sum.inl_ne_inr e)
        rintro ⟨i, e, -⟩; exact GG.unc v i e
    · show g ((T j).symm (ι j (1, F j b))) = _
      have q : (T j).symm (f j b) = (c j (.inl b))⁻¹ • hom (Q j) (.inl b) := by
        rw [LinearEquiv.symm_apply_eq, map_smul, hT, smul_smul, inv_mul_cancel₀ (c0 j _).ne', one_smul]; rfl
      have q2 : g (hom (Q j) (.inl b)) = m (.inl b) • ((1 : ℝ), w (σ (.inl b))) := (hg (.inl b)).2
      rw [hι, q, map_smul, q2, smul_smul]; rfl
  · intro j L
    constructor
    · rintro ⟨κ, _, w, σ, -, hσ, wL⟩
      obtain ⟨g, k, hk⟩ := (br j κ w σ).1 hσ
      obtain ⟨g', hg'⟩ := PT4.Du.adj g.symm
      have val : ∀ F V, g' (HF A s j F) ⬝ᵥ T1 (hom (w ∘ σ) V) = k V * (HF A s j F ⬝ᵥ XV f x j V) := fun F V => by
        have e2 : T1 (hom (w ∘ σ) V) = k V • g (XV f x j V) := (hk V).2
        rw [hg', e2, map_smul, LinearEquiv.symm_apply_apply, dotProduct_smul, smul_eq_mul]
      obtain ⟨j', h1, h2⟩ := real_coreL HH GG LK (fun V => T1 (hom (w ∘ σ) V)) (fun F => g' (HF A s j F)) fun F V => by
        rw [val, ← HF_tab HH GG j]
        exact ⟨mul_nonneg (hk V).1.le ((p j).nn F V), by rw [mul_eq_zero, or_iff_right (hk V).1.ne']⟩
      obtain rfl : j = j' := uq j j' κ w σ hσ ((br j' κ w σ).2 h1)
      refine h2 L fun V a => ?_
      rcases hT1 (w (σ V)) a with h | ⟨m, h⟩
      · show T1 (1, w (σ V)) a ∈ L; rw [h]; exact one_mem _
      · show T1 (1, w (σ V)) a ∈ L; rw [h]; exact wL _ _
    · intro ho
      refine ⟨_, inferInstance, Q j, Equiv.refl _, hQ j, ⟨LinearEquiv.refl ℝ _, fun _ => 1, fun i => ⟨one_pos, (one_smul ℝ _).symm⟩⟩, fun V a => ?_⟩
      have key : ∀ (b : ℝ) (z : EV (D + 2)), b ≠ 0 → (∀ a, b * z a ∈ L) → (l ⬝ᵥ z)⁻¹ * z ((i0 j).succAbove a) ∈ L := fun b z b0 hz => by
        have : (l ⬝ᵥ z)⁻¹ * z ((i0 j).succAbove a) = (l ⬝ᵥ (b • z))⁻¹ * (b * z ((i0 j).succAbove a)) := by
          rw [dotProduct_smul, smul_eq_mul, mul_inv]
          calc _ = (b⁻¹ * b) * ((l ⬝ᵥ z)⁻¹ * z ((i0 j).succAbove a)) := by rw [inv_mul_cancel₀ b0, one_mul]
            _ = _ := by ring
        rw [this]
        exact mul_mem (inv_mem (sum_mem fun i _ => mul_mem (lL j L ho i) (hz i))) (hz _)
      rw [hQv]
      rcases V with b | q
      · exact key 1 _ one_ne_zero fun a => by rw [one_mul]; exact fL j L ho b a
      · obtain ⟨b, b0, hb⟩ := xL j L ho q.1 q.2
        exact key b _ b0.ne' hb

end

end PT4.Fdm
