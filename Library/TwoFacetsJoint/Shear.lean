/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.ExplicitFrames

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

Two marked facets, examples.
All hypotheses of `facetPair` are checked: four independent vectors are a tetrahedron in which each set of vertices is a face; the corner 0; 1, 2, 3; l1, l2 are two coordinates; M is one step `ele` and one step `dia`.

Notes on the statements. The theorem is used with no change. It is not proved that the joint classes of (g, g'_t) are different for different t; the realization has class space R in each case. No cited theorem.

=== STATEMENTS
* fac3_li : Four independent vectors: a tetrahedron, each set of vertices is a face
-/

/-! # Two facets joint: shear

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jl

open PT4.Dm PT4.Jc PT4.Fp PT4.Fdm

/-- four independent vectors: a tetrahedron, each set of vertices is a face -/
theorem fac3_li {g : Fin 4 → EV 5} (h : LinearIndependent ℝ g) : Fac3 (Set.univ : Set (Set (Fin 4))) g := by
  classical
  have fc : ∀ Z, Fc g Z := fun Z => by
    obtain ⟨T, hT⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination ℝ g) (LinearMap.ker_eq_bot'.2 fun c hc => funext (Fintype.linearIndependent_iff.1 h c (by rwa [Fintype.linearCombination_apply] at hc)))
    let c : EV 4 := fun i => if i ∈ Z then 0 else 1
    let χ : Dual ℝ (EV 5) := (vd c).comp T
    have hχ : ∀ v, dv χ ⬝ᵥ g v = if v ∈ Z then 0 else 1 := fun v => by
      have e : T (g v) = Pi.single v 1 := by
        have := LinearMap.congr_fun hT (Pi.single v 1)
        rwa [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul] at this
      rw [dv_dot]; show vd c (T (g v)) = _
      rw [e, vd_apply, dotProduct_single, mul_one]
    exact ⟨dv χ, fun v hv => by rw [hχ, ite_eq_left hv], fun v hv => by rw [hχ, ite_eq_right hv]; exact one_pos⟩
  exact ⟨by rw [finrank_span_eq_card h, Fintype.card_fin], fc _, fun v => fc _, fun Z => ⟨fun _ => trivial, fun _ => fc Z⟩⟩

/-- the facet of the tetrahedron without the vertex t -/
def cot (t : Fin 4) : Ft (Set.univ : Set (Set (Fin 4))) := ⟨{t}ᶜ, trivial, fun q => by have := Set.eq_univ_iff_forall.1 q t; exact this rfl, fun Z' _ n s => by
  refine Set.Subset.antisymm (fun v hv => ?_) s
  rintro rfl
  exact n (Set.eq_univ_of_forall fun u => by by_cases q : u = v; exacts [q ▸ hv, s q])⟩

theorem cot_all (f : Ft (Set.univ : Set (Set (Fin 4)))) : ∃ t, f = cot t := by
  obtain ⟨t, ht⟩ := (Set.ne_univ_iff_exists_notMem _).1 f.2.2.1
  exact ⟨t, Subtype.ext (f.2.2.2 _ trivial (cot t).2.2.1 fun v hv q => ht (q ▸ hv)).symm⟩

theorem cor_cot : Cor (fun (f : Ft (Set.univ : Set (Set (Fin 4)))) v => v ∈ f.1) 0 1 2 3 (cot 3) (cot 2) := by
  have m : ∀ t v, v ∈ (cot t).1 ↔ v ≠ t := fun t v => Iff.rfl
  have E : ∀ a b : Fin 4, b ≠ a → Ed (fun (f : Ft (Set.univ : Set (Set (Fin 4)))) v => v ∈ f.1) a b := fun a b h => ⟨h, fun t ht => by
    by_contra q; push Not at q; exact ht (cot t) ((m _ _).2 q.1.symm) ((m _ _).2 q.2.symm) rfl⟩
  refine ⟨E _ _ (by decide), E _ _ (by decide), E _ _ (by decide), by decide, by decide, by decide, (m _ _).2 (by decide), (m _ _).2 (by decide), (m _ _).2 (by decide), (m _ _).2 (by decide), (m _ _).2 (by decide), (m _ _).2 (by decide), fun f h1 h2 => ?_, fun w h1 h2 => ?_, fun w h1 h2 => ?_⟩
  · obtain ⟨t, rfl⟩ := cot_all f
    have h1 := (m _ _).1 h1; have h2 := (m _ _).1 h2
    fin_cases t
    exacts [absurd rfl h1, absurd rfl h2, .inr rfl, .inl rfl]
  · have h1 := h1.1; have h2 := (m _ _).1 h2
    fin_cases w
    exacts [absurd rfl h1, .inl rfl, .inr rfl, absurd rfl h2]
  · have h1 := h1.1; have h2 := (m _ _).1 h2
    fin_cases w
    exacts [absurd rfl h1, .inl rfl, absurd rfl h2, .inr rfl]

def tg : Fin 4 → EV 5 := ![![0, 1, 0, 0, 0], ![0, 1, 1, 0, 0], ![0, 1, 0, 1, 0], ![0, 1, 0, 0, 1]]

theorem tg_li : LinearIndependent ℝ tg := by
  rw [Fintype.linearIndependent_iff]
  intro c h
  have e : ∀ a, ∑ i, c i * tg i a = 0 := fun a => by simpa [Finset.sum_apply] using congrFun h a
  have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4
  simp [Fin.sum_univ_four, tg] at e1 e2 e3 e4
  intro i; fin_cases i
  · show c 0 = 0; rw [e2, e3, e4] at e1; linarith
  exacts [e2, e3, e4]

end PT4.Jl
