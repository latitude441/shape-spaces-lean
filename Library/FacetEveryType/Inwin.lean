/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryType.Half
public import Library.FacetEveryType.StarVert

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

`starVert` gives the vertices w P f for all P near P0 with one table. By `verts_match` the list of vertices in `InWin` is this list up to names and positive factors, and `nor` does not see positive factors; so the pins of `InWin` serve the list w (`win_data`). All conditions `OC` are strict inequalities between functions that are continuous at P0, so they hold near P0 with the same G (`oc_open`).

Notes on the statements. No cited theorem.

=== STATEMENTS
* star_data : The vertices, table and stars near P0, from `starVert`
-/

/-! # Facet every type: inwin

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Pb

open PT4.Fv (E5)

open PT4.Pa

section

variable {X : Type} [TopologicalSpace X] {x0 : X}

theorem dot_at {a b : X → E5} (ha : ContinuousAt a x0) (hb : ContinuousAt b x0) : ContinuousAt (fun x => a x ⬝ᵥ b x) x0 := by
  have a' := fun i => (continuousAt_pi.1 ha) i
  have b' := fun i => (continuousAt_pi.1 hb) i
  simp only [dot5]
  exact ((((a' 0).mul (b' 0)).add ((a' 1).mul (b' 1))).add ((a' 2).mul (b' 2))).add ((a' 3).mul (b' 3)) |>.add ((a' 4).mul (b' 4))

theorem nor_at {y : X → E5} (h : ContinuousAt y x0) (h4 : y x0 4 ≠ 0) : ContinuousAt (fun x => nor (y x)) x0 := by
  have y' := fun i => (continuousAt_pi.1 h) i
  refine continuousAt_pi.2 fun i => ?_
  fin_cases i
  · exact (y' 1).div (y' 4) h4
  · exact ((y' 2).div (y' 4) h4).sub continuousAt_const
  · exact (y' 3).div (y' 4) h4
  · exact continuousAt_const

theorem hat_at {G : X → Fin 3 → ℝ} (h : ContinuousAt G x0) : ContinuousAt (fun x => Wv4 (hat (G x))) x0 := by
  have G' := fun i => (continuousAt_pi.1 h) i
  refine continuousAt_pi.2 fun i => ?_
  fin_cases i
  · exact (continuousAt_const.sub (G' 1)).add continuousAt_const
  · exact G' 0
  · exact continuousAt_const.add (G' 1)
  · exact G' 2
  · exact continuousAt_const

variable {I V : Type} [Finite I] [Finite V] {y : X → V → E5} {P : X → I → E5} {G : X → I → Fin 3 → ℝ}

theorem cfg_at (hy : ContinuousAt y x0) (hP : ContinuousAt P x0) (hG : ContinuousAt G x0) (y4 : ∀ f, y x0 f 4 ≠ 0) (p0 : ∀ e, P x0 e 0 ≠ 0) :
    ContinuousAt (fun x => cfg (fun f => nor (y x f)) (P x) (G x)) x0 := by
  refine continuousAt_pi.2 fun o => ?_
  rcases o with f | e
  · exact nor_at ((continuousAt_pi.1 hy) f) (y4 f)
  · exact geo_cont ((continuousAt_pi.1 hP) e) ((continuousAt_pi.1 hG) e) (p0 e)

end

/-- the vertices, table and stars near P0, from `starVert` -/
theorem star_data {I : Type} [Fintype I] {P0 : I → E5} (S : Star (-tauv) P0) : ∃ (V : Type) (_ : Fintype V) (inc : V → I → Prop) (w : (I → E5) → V → E5),
    (∀ (p : I → E5) (d : I → ℝ), w (fun e => p e + d e • tauv) = w p) ∧ Continuous w ∧ (∀ p : I → E5, (∀ e a, IsAlgebraic ℚ (p e a)) → ∀ f a, IsAlgebraic ℚ (w p f a)) ∧
    ∀ᶠ P in 𝓝 P0, Star (-tauv) P ∧ Verts P (w P) inc := by
  obtain ⟨V, iV, inc, w, a1, a2, a3, a4, a5, a6, a7⟩ := starVert I (-tauv) P0 S
  refine ⟨V, iV, inc, w, fun p d => ?_, continuous_pi a2, fun p hp => a3 p (fun a => ?_) hp, a7.mono fun P h => ⟨h.1, ?_⟩⟩
  · funext f
    rw [← a1 p (fun e => -d e) f]
    simp only [neg_smul, smul_neg, neg_neg]
  · fin_cases a
    · exact (isAlgebraic_one (R := ℚ) (A := ℝ)).neg
    · simpa [tauv] using (isAlgebraic_zero (R := ℚ) (A := ℝ))
    · exact (isAlgebraic_one (R := ℚ) (A := ℝ)).neg
    · simpa [tauv] using (isAlgebraic_zero (R := ℚ) (A := ℝ))
    · exact (show IsAlgebraic ℚ (18 : ℝ) by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (18 : ℚ)).neg
  · have t : ∀ y : E5, -tauv ⬝ᵥ y = 0 ↔ tauv ⬝ᵥ y = 0 := fun y => by rw [neg_dotProduct, neg_eq_zero]
    exact ⟨fun f => (h.2.1 f).1, fun f => (t _).1 (h.2.1 f).2.1, fun e f => (h.2.1 f).2.2 e, fun y hy => h.2.2 y ((t _).2 hy), a4, a5, a6⟩

end PT4.Pb
