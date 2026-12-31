/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyEveryType.Half
public import Library.FacetFamilyEveryType.StepDefs
public import Library.FacetEveryType.Inwin

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`PT4.Fm.InWinOpenR`: to lie well in the rational window is an open condition.
K, u, z do not change.

Notes on the statements. `star_data` is imported. No cited theorem.

=== STATEMENTS
* inWinOpenR : If a star lies well in the rational window, then so do all lists of forms near it, with the same pins (`inWinOpenR`, the statement `InWinOpenR`).
* win_data : The pins of `InWin` for a given list of the vertices
-/

/-! # Facet family every type: inwin

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Fm

open PT4.Fv (E5)

open PT4.Pa

open PT4.Pb

/-- the open conditions of `InWin` -/
structure OC {I V : Type} {m : ℕ} (K : ℝ) (u z : Fin m → ℝ) (q : Fin m → Option (V ⊕ I)) (y : V → E5) (P : I → E5) (G : I → Fin 3 → ℝ) : Prop where
  y4 : ∀ f, 0 < y f 4
  pos : ∀ e, 0 < P e 0
  good : Good4 u z q (cfg (fun f => nor (y f)) P G)
  s1 : ∀ e, P e ⬝ᵥ Wv4 (hat (G e)) < 0
  s2 : ∀ e e', e' ≠ e → 0 < P e ⬝ᵥ Wv4 (hat (G e'))
  s3 : ∀ e e', e' ≠ e → (P e ⬝ᵥ Wv4 (hat (G e))) * (P e' ⬝ᵥ Wv4 (hat (G e'))) < (P e ⬝ᵥ Wv4 (hat (G e'))) * (P e' ⬝ᵥ Wv4 (hat (G e)))
  core : ∀ e v, ¬ IsW v → 0 < P e ⬝ᵥ x4 K u z q (cfg (fun f => nor (y f)) P G) v
  slo : ∀ e j, u j - P e 1 / P e 0 ≠ 0

section

variable {X : Type} [TopologicalSpace X] {x0 : X} {I V : Type} [Finite I] [Finite V] {y : X → V → E5} {P : X → I → E5} {G : X → I → Fin 3 → ℝ}

theorem oc_open {m : ℕ} [NeZero (7 * m + 2)] {K : ℝ} {u z : Fin m → ℝ} {q : Fin m → Option (V ⊕ I)} (hy : ContinuousAt y x0) (hP : ContinuousAt P x0) (hG : ContinuousAt G x0)
    (h : OC K u z q (y x0) (P x0) (G x0)) : ∀ᶠ x in 𝓝 x0, OC K u z q (y x) (P x) (G x) := by
  have cf := cfg_at hy hP hG (fun f => (h.y4 f).ne') fun e => (h.pos e).ne'
  have cP := fun e => (continuousAt_pi.1 hP) e
  have cH := fun e => hat_at ((continuousAt_pi.1 hG) e)
  have cd := fun e e' => dot_at (cP e) (cH e')
  have c0 := fun e i => (continuousAt_pi.1 (cP e)) i
  have cx := fun v => (continuousAt_pi.1 ((x4_c K u z q).continuousAt.comp cf)) v
  have e1 : ∀ᶠ x in 𝓝 x0, ∀ f, 0 < y x f 4 := eventually_all.2 fun f => ((continuousAt_pi.1 ((continuousAt_pi.1 hy) f)) 4).eventually (lt_mem_nhds (h.y4 f))
  have e2 : ∀ᶠ x in 𝓝 x0, ∀ e, 0 < P x e 0 := eventually_all.2 fun e => (c0 e 0).eventually (lt_mem_nhds (h.pos e))
  have e3 := cf.eventually (good4_open h.good)
  have e4 : ∀ᶠ x in 𝓝 x0, ∀ e, P x e ⬝ᵥ Wv4 (hat (G x e)) < 0 := eventually_all.2 fun e => (cd e e).eventually (gt_mem_nhds (h.s1 e))
  have e5 : ∀ᶠ x in 𝓝 x0, ∀ e e', e' ≠ e → 0 < P x e ⬝ᵥ Wv4 (hat (G x e')) := eventually_all.2 fun e => eventually_all.2 fun e' => by
    by_cases k : e' = e
    · exact Eventually.of_forall fun x a => absurd k a
    · exact ((cd e e').eventually (lt_mem_nhds (h.s2 e e' k))).mono fun x a _ => a
  have e6 : ∀ᶠ x in 𝓝 x0, ∀ e e', e' ≠ e → (P x e ⬝ᵥ Wv4 (hat (G x e))) * (P x e' ⬝ᵥ Wv4 (hat (G x e'))) < (P x e ⬝ᵥ Wv4 (hat (G x e'))) * (P x e' ⬝ᵥ Wv4 (hat (G x e))) :=
    eventually_all.2 fun e => eventually_all.2 fun e' => by
      by_cases k : e' = e
      · exact Eventually.of_forall fun x a => absurd k a
      · exact (((cd e e).mul (cd e' e')).eventually_lt ((cd e e').mul (cd e' e)) (h.s3 e e' k)).mono fun x a _ => a
  have : Finite (Nm m (V ⊕ I)) := inferInstance
  have e7 : ∀ᶠ x in 𝓝 x0, ∀ e v, ¬ IsW v → 0 < P x e ⬝ᵥ x4 K u z q (cfg (fun f => nor (y x f)) (P x) (G x)) v := eventually_all.2 fun e => eventually_all.2 fun v => by
    by_cases k : IsW v
    · exact Eventually.of_forall fun x a => absurd k a
    · exact ((dot_at (cP e) (cx v)).eventually (lt_mem_nhds (h.core e v k))).mono fun x a _ => a
  have e8 : ∀ᶠ x in 𝓝 x0, ∀ e j, u j - P x e 1 / P x e 0 ≠ 0 := eventually_all.2 fun e => eventually_all.2 fun j =>
    (continuousAt_const.sub ((c0 e 1).div (c0 e 0) (h.pos e).ne')).eventually (isOpen_ne.mem_nhds (h.slo e j))
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8] with x a1 a2 a3 a4 a5 a6 a7 a8
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩

end

/-- the pins of `InWin` for a given list of the vertices -/
theorem win_data {I V : Type} [Fintype I] [Fintype V] {P0 : I → E5} {y : V → E5} {inc : V → I → Prop} (A : Verts P0 y inc) (h : InWinR P0) :
    ∃ (m : ℕ) (K γ : ℝ) (u z : Fin m → ℝ) (q : Fin m → Option (V ⊕ I)) (G : I → Fin 3 → ℝ), Pn4 K γ u z q ∧ (IsRat K ∧ (∀ j, IsRat (u j)) ∧ ∀ j, IsRat (z j)) ∧ OC K u z q y P0 G := by
  obtain ⟨-, V', iV', x, inc', m, K, γ, u, z, q, G, B, x40, Pn, al, pos, good, s1, s2, s3, core, slo⟩ := h
  obtain ⟨σ, hσ⟩ := verts_match B A
  let τ : V ⊕ I ≃ V' ⊕ I := Equiv.sumCongr σ (Equiv.refl I)
  have e : (fun o => cfg (fun f => nor (x f)) P0 G (τ o)) = cfg (fun f => nor (y f)) P0 G := by
    funext o
    rcases o with f | e
    · obtain ⟨c, c0, hc⟩ := hσ f
      show nor (x (σ f)) = nor (y f)
      rw [hc, nor_smul c0.ne']
    · rfl
  refine ⟨m, K, γ, u, z, req q τ, G, Pn.re τ, al, ⟨fun f => ?_, pos, e ▸ good.re τ, s1, s2, s3, fun e' v hv => ?_, slo⟩⟩
  · obtain ⟨c, c0, hc⟩ := hσ f
    have := x40 (σ f)
    rw [hc] at this
    exact pos_of_mul_pos_right this c0.le
  · rw [← e, x4_re]
    exact core e' _ fun k => hv ((nre_W τ v).1 k)

theorem inWinOpenR : InWinOpenR := by
  intro I _ P0 h
  obtain ⟨V, iV, inc, w, -, wc, -, ev⟩ := star_data h.1
  obtain ⟨m, K, γ, u, z, q, G, Pn, al, oc⟩ := win_data ev.self_of_nhds.2 h
  have : NeZero (7 * m + 2) := ⟨by omega⟩
  filter_upwards [ev, oc_open (y := w) (P := fun P => P) (G := fun _ => G) wc.continuousAt continuousAt_id continuousAt_const oc] with P h1 h2
  exact ⟨h1.1, V, iV, w P, inc, m, K, γ, u, z, q, G, h1.2, h2.y4, Pn, al, h2.pos, h2.good, h2.s1, h2.s2, h2.s3, h2.core, h2.slo⟩

end PT4.Fm
