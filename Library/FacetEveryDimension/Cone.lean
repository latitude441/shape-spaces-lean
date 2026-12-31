/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.WinDefs
public import Library.FacetEveryType.Alg
public import Library.FacetGeneric.Pins

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

(1) z e = the sum of the y f with inc f e: P e . z e = 0; P e' . z e > 0 for e' /= e, because the vector of `Star.fac` is a sum of y f with factors >= 0 and only f on e occur. v = the sum of all y f: P e . v > 0. G e = z e - t v, t > 0 rational. For small t all strict conditions hold: P e . G e = -t P e . v < 0; A D = t^2 (..) < B C. S = the sum of the P e; S . y f > 0 and S . G e > 0. D (inl f) = the sum of the P e with inc f e; D (inr e) = P e + s S with s = -(P e . G e)/(S . G e) > 0. The signs follow from `Inc`. u0: a rational vector near the vector of `Star.up`.
(2) D c is not 0 on W = {h0 = 0, S = 0}: for c' /= c take T c' - (S . T c'/S . T c) T c. So W has a vector that is no zero of any D c (`avoid`); it is the first vector of a basis w of W. Take rational vectors near the w_i and project them to W along q = y f/(S . y f) and p = (u0 - (S . u0) q)/(h0 . u0). The projection has algebraic coefficients, so the new basis of W is algebraic, and still D c . w_0 /= 0.
(3) T c = (S . T c) q + sum tau_i w_i. b_x = w_0, b_z = w_1, b_s = w_3, .., b_X = q - M w_2, b_Z = q + M w_2. The coordinates X and Z are (S . T c -+ tau_2/M)/2 > 0 for large M.

Notes on the statements. No genericity, no cited theorem.

=== STATEMENTS
* avoid : The statement `ConeFrame r` holds for each r >= 0. Finitely many forms, each not 0 on a subspace, have a common non-zero in it (`avoid`).
-/

/-! # Facet every dimension: cone

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Dm.W

open PT4.Dm

open PT4.Pa (RA raI ra_rat ra_dot)

/-! ### tools -/
theorem lin_ev {a : ℝ} (b : ℝ) (h : 0 < a) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < a - t * b := by
  have c : Continuous fun t : ℝ => a - t * b := by fun_prop
  exact nhdsWithin_le_nhds (c.continuousAt.eventually (lt_mem_nhds (by simpa using h)))

/-- rational vectors near given ones -/
theorem rat_near {ι : Type} [Fintype ι] {μ : ℕ} {v : ι → EV μ} {U : (ι → EV μ) → Prop} (h : ∀ᶠ f in 𝓝 v, U f) : ∃ f : ι → EV μ, (∀ i a, f i a ∈ RA) ∧ U f := by
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 h
  have rat : ∀ i a, ∃ q : ℚ, |(q : ℝ) - v i a| < ε := fun i a => by
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show v i a - ε < v i a + ε by linarith)
    exact ⟨q, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  choose q hq using rat
  exact ⟨fun i a => q i a, fun i a => ra_rat _, hε ((dist_pi_lt_iff ε0).2 fun i => (dist_pi_lt_iff ε0).2 fun a => hq i a)⟩

theorem dot_c {μ : ℕ} (D : EV μ) : Continuous fun y : EV μ => D ⬝ᵥ y := by unfold dotProduct; fun_prop

theorem avoid {μ : ℕ} {C : Type} [Fintype C] {D : C → EV μ} {W : Submodule ℝ (EV μ)} (h : ∀ c, ∃ w ∈ W, D c ⬝ᵥ w ≠ 0) : ∃ w ∈ W, ∀ c, D c ⬝ᵥ w ≠ 0 := by
  classical
  suffices H : ∀ s : Finset C, ∃ w ∈ W, ∀ c ∈ s, D c ⬝ᵥ w ≠ 0 by
    obtain ⟨w, hw, h⟩ := H Finset.univ; exact ⟨w, hw, fun c => h c (Finset.mem_univ c)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, W.zero_mem, fun c hc => by simp at hc⟩
  | insert c s hc ih =>
    obtain ⟨w, hw, h1⟩ := ih
    obtain ⟨x, hx, h2⟩ := h c
    by_cases k : D c ⬝ᵥ w = 0
    swap; · exact ⟨w, hw, fun c' h' => by rcases Finset.mem_insert.1 h' with rfl | h'; exacts [k, h1 c' h']⟩
    have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ c' : s, D c'.1 ⬝ᵥ (w + t • x) ≠ 0 := eventually_all.2 fun c' => by
      have cn : Continuous fun t : ℝ => D c'.1 ⬝ᵥ (w + t • x) := (dot_c _).comp (by fun_prop)
      exact nhdsWithin_le_nhds (cn.continuousAt.eventually (isOpen_ne.mem_nhds (by simpa using h1 c'.1 c'.2)))
    obtain ⟨t, t0, ht⟩ := PT4.Fb.rat_ev ev
    refine ⟨w + (t : ℝ) • x, W.add_mem hw (W.smul_mem _ hx), fun c' h' => ?_⟩
    rcases Finset.mem_insert.1 h' with rfl | h'
    · rw [dotProduct_add, k, zero_add, dotProduct_smul, smul_eq_mul]; exact mul_ne_zero t0.ne' h2
    · exact ht ⟨c', h'⟩

theorem ext_li {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {w : V} (w0 : w ≠ 0) : ∀ m : ℕ, m + 1 ≤ finrank ℝ V → ∃ v : Fin (m + 1) → V, LinearIndependent ℝ v ∧ v 0 = w
  | 0, _ => ⟨fun _ => w, (linearIndependent_unique_iff (ι := Fin 1) (v := fun _ => w)).2 w0, rfl⟩
  | m + 1, h => by
    obtain ⟨v, hv, v0⟩ := ext_li w0 m (by omega)
    obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hv (by omega)
    exact ⟨Fin.snoc v x, hx, by rw [← v0, ← Fin.castSucc_zero]; exact Fin.snoc_castSucc (α := fun _ => V) x v 0⟩

/-! ### the basis -/
/-- the projection to {h0 = 0, S = 0} -/
def prj {μ : ℕ} (h0 S p q v : EV μ) : EV μ := v - (h0 ⬝ᵥ v) • p - (S ⬝ᵥ v) • q

end PT4.Dm.W
