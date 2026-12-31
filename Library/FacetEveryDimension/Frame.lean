/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Open
public import Library.FacetEveryType.Alg

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

THE FRAME: a linear isomorphism θ : FF r -> R^(r+5) from a vector U off the hyperplane h0 = 0, a basis of the hyperplane and the place Q of h0.
θ w = Q w U + sum of co w k β k, where co w = the coefficients of x, X, z, Z, s_1, .., s_r in w, Q = the value at one point. If θ w = 0 then h0 gives Q w = 0, then all co w k = 0, then the constant coefficient is 0. Dimensions agree. `wf Q a t`: the function with the coefficients a and the value t at Q; θ (wf Q a t) = t U + sum a k β k. If U, β, Q are algebraic then θ and its inverse have algebraic coefficients: the matrix with these columns has an inverse with algebraic entries (`iv`).

Notes on the statements. No cited theorem.

=== STATEMENTS
* frame : Here d = r + 4 and the vectors are in R^(r+5), for any r >= 0. A linear bijection between the functions of the window and R^(r+5), from a vector off the hyperplane h0 = 0, a basis of the hyperplane and the place of h0 (`frame`); with algebraic data it and its inverse are algebraic.
* ff_ext : a function is known from its coefficients and its value at Q
-/

/-! # Facet every dimension: frame

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Dm.W

export PT4.Pa (iv)

end PT4.Dm.W

open Module Matrix

namespace PT4.Dm.W

open PT4.Dm

open PT4.Dim (F5 FF Ix)

open PT4.Pa (RA raI ra_rat ra_dot iv iv_mul ra_iv)

variable {r : ℕ}

/-- the coefficient of the coordinate k, as a form -/
def coL (r : ℕ) : Fin 4 ⊕ Fin r → Dual ℝ (FF r) := Sum.elim (fun i => (LinearMap.proj i.succ).comp (LinearMap.fst ℝ F5 (Fin r → ℝ))) fun l => (LinearMap.proj l).comp (LinearMap.snd ℝ F5 (Fin r → ℝ))

theorem coL_l (i : Fin 4) (w : FF r) : coL r (.inl i) w = w.1 i.succ := rfl

theorem coL_r (l : Fin r) (w : FF r) : coL r (.inr l) w = w.2 l := rfl

/-- the function with the coefficients a, without a constant -/
def mk0 (a : Fin 4 ⊕ Fin r → ℝ) : FF r := (Fin.cons 0 fun i => a (.inl i), fun l => a (.inr l))

/-- the function with the coefficients a and the value t at Q -/
noncomputable def wf (Q : Dual ℝ (FF r)) (a : Fin 4 ⊕ Fin r → ℝ) (t : ℝ) : FF r := mk0 a + (t - Q (mk0 a)) • (PT4.Dim.one, 0)

theorem co_one (k : Fin 4 ⊕ Fin r) : coL r k (PT4.Dim.one, 0) = 0 := by
  rcases k with i | l
  · rw [coL_l]; fin_cases i <;> simp [PT4.Dim.one]
  · rfl

theorem co_mk0 (a : Fin 4 ⊕ Fin r → ℝ) (k : Fin 4 ⊕ Fin r) : coL r k (mk0 a) = a k := by
  rcases k with i | l
  · rfl
  · rfl

theorem co_wf (Q : Dual ℝ (FF r)) (a) (t : ℝ) (k : Fin 4 ⊕ Fin r) : coL r k (wf Q a t) = a k := by
  unfold wf; rw [map_add, map_smul, co_one, co_mk0, smul_zero, add_zero]

theorem Q_wf {Q : Dual ℝ (FF r)} (h : Q (PT4.Dim.one, 0) = 1) (a) (t : ℝ) : Q (wf Q a t) = t := by
  unfold wf; rw [map_add, map_smul, h, smul_eq_mul]; ring

theorem wf_t (Q : Dual ℝ (FF r)) (a) (t : ℝ) : wf Q a t = wf Q a 0 + t • (PT4.Dim.one, 0) := by
  unfold wf; rw [add_assoc, ← add_smul]; congr 2; ring

/-- a function is known from its coefficients and its value at Q -/
theorem ff_ext {Q : Dual ℝ (FF r)} (h : Q (PT4.Dim.one, 0) = 1) {w w' : FF r} (h1 : ∀ k, coL r k w = coL r k w') (h2 : Q w = Q w') : w = w' := by
  have e : w - w' = ((w - w').1 0) • (PT4.Dim.one, 0) := by
    refine Prod.ext (funext fun i => ?_) (funext fun l => ?_)
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp [PT4.Dim.one]
      · have := h1 (.inl i)
        rw [coL_l, coL_l] at this
        show w.1 i.succ - w'.1 i.succ = _ * PT4.Dim.one i.succ
        rw [this, sub_self]; fin_cases i <;> simp [PT4.Dim.one]
    · have := h1 (.inr l)
      rw [coL_r, coL_r] at this
      show w.2 l - w'.2 l = _ * (0 : ℝ)
      rw [this, sub_self, mul_zero]
  have k := congrArg Q e
  rw [map_sub, h2, sub_self, map_smul, h, smul_eq_mul, mul_one] at k
  rw [← k, zero_smul] at e
  exact sub_eq_zero.1 e

/-- THE FRAME -/
theorem frame {Q : Dual ℝ (FF r)} (hQ : Q (PT4.Dim.one, 0) = 1) {h0 U : EV (r + 5)} (hU : h0 ⬝ᵥ U ≠ 0) {β : Fin 4 ⊕ Fin r → EV (r + 5)} (hβ : ∀ k, h0 ⬝ᵥ β k = 0) (li : LinearIndependent ℝ β) :
    ∃ θ : FF r ≃ₗ[ℝ] EV (r + 5), ∀ w, θ w = Q w • U + ∑ k, coL r k w • β k := by
  let F : FF r →ₗ[ℝ] EV (r + 5) := Q.smulRight U + ∑ k, (coL r k).smulRight (β k)
  have hF : ∀ w, F w = Q w • U + ∑ k, coL r k w • β k := fun w => by simp [F, LinearMap.sum_apply]
  have inj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    rw [hF] at hw
    have e : h0 ⬝ᵥ (Q w • U + ∑ k, coL r k w • β k) = Q w * h0 ⬝ᵥ U := by
      rw [dotProduct_add, dotProduct_smul, dotProduct_sum, Finset.sum_eq_zero fun k _ => by rw [dotProduct_smul, hβ, smul_zero], add_zero, smul_eq_mul]
    rw [hw, dotProduct_zero] at e
    have q0 : Q w = 0 := (mul_eq_zero.1 e.symm).resolve_right hU
    rw [q0, zero_smul, zero_add] at hw
    exact ff_ext hQ (fun k => by rw [Fintype.linearIndependent_iff.1 li _ hw k, map_zero]) (by rw [q0, map_zero])
  exact ⟨LinearEquiv.ofInjectiveOfFinrankEq F inj (by simp; ring), hF⟩

theorem frame_wf {Q : Dual ℝ (FF r)} (hQ : Q (PT4.Dim.one, 0) = 1) {U : EV (r + 5)} {β : Fin 4 ⊕ Fin r → EV (r + 5)} {θ : FF r ≃ₗ[ℝ] EV (r + 5)} (hθ : ∀ w, θ w = Q w • U + ∑ k, coL r k w • β k) (a) (t : ℝ) :
    θ.symm (t • U + ∑ k, a k • β k) = wf Q a t := by
  rw [LinearEquiv.symm_apply_eq, hθ, Q_wf hQ]; simp only [co_wf]

end PT4.Dm.W
