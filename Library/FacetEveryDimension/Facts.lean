/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Rays
public import Library.FacetEveryDimension.Cone

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

`pinsEx`: the rational pins of `rays1`, scaled by N (x, z) and N^2 (X, Z), N = 6 times a common denominator: u, v are integers, |u - u'| >= 6, the place of h0 is (0, N^2; 0, N^2; 1/2). `winFacts`: take K-vectors T c and the basis b from `coneFrame`, β k = κ k b k, U = u0 / τ with a small rational τ > 0, θ = the frame of (U, β, place of h0). Then in the frame T c is the function of `pinsEx`, and the further vector geo e is this function plus τ k_e with k_e = -(P0 e . G e)/(P0 e . u0) > 0. The point of P0 e is the place of h0 plus τ times a fixed vector. So all strict conditions hold for small τ, because they hold for τ = 0. (In the rays the value at K-vectors does not depend on τ.) `lift` = τ k_e > 0; `ab` at e, e' is P0 e . G e', so `s2`, `s3` are the clauses of `coneFrame`. At last W and Δ are large.

Notes on the statements. No cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Facet every dimension: facts

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Dm.W

open PT4.Dm

open PT4.Dim (F5 FF Ix)

open PT4.Pa (RA raI ra_rat ra_dot)

variable {r : ℕ}

theorem comden {ι : Type} [Fintype ι] (f : ι → ℚ) : ∃ N : ℕ, 0 < N ∧ ∀ i, ∃ m : ℤ, (N : ℚ) * f i = m := by
  classical
  refine ⟨∏ i, (f i).den, Finset.prod_pos fun i _ => (f i).den_pos, fun i => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (f i).den) (Finset.mem_univ i)
  refine ⟨k * (f i).num, ?_⟩
  rw [hk]
  push_cast
  have := Rat.den_mul_eq_num (f i)
  linear_combination (k : ℚ) * this

theorem pf_frame {R : ℝ} {U : EV (r + 5)} {β : Fin 4 ⊕ Fin r → EV (r + 5)} {θ : FF r ≃ₗ[ℝ] EV (r + 5)} (hθ : ∀ w, θ w = Qs r R w • U + ∑ k, coL r k w • β k) (n : EV (r + 5)) (c : ℝ) (hc : c ≠ 0) (ρ : Fin 4 ⊕ Fin r → ℝ) (h0 : n ⬝ᵥ U = c) (h : ∀ k, n ⬝ᵥ β k = c * ρ k) :
    pf θ n = c • pnt (ρ (.inl 0), R + ρ (.inl 1)) (ρ (.inl 2), R + ρ (.inl 3)) fun l => 1 / 2 + ρ (.inr l) := by
  refine LinearMap.ext fun w => ?_
  show n ⬝ᵥ θ w = _
  rw [hθ, dotProduct_add, dotProduct_smul, dotProduct_sum, h0, Fintype.sum_sum_type, Fin.sum_univ_four, LinearMap.smul_apply, pnt_all, Qs, pnt_all]
  simp only [dotProduct_smul, h, smul_eq_mul, coL_r, add_mul, Finset.sum_add_distrib]
  have e : ∑ l, w.2 l * (c * ρ (.inr l)) = c * ∑ l, ρ (.inr l) * w.2 l := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  have c0 : coL r (.inl 0) w = w.1 1 := rfl
  have c1 : coL r (.inl 1) w = w.1 2 := rfl
  have c2 : coL r (.inl 2) w = w.1 3 := rfl
  have c3 : coL r (.inl 3) w = w.1 4 := rfl
  rw [e, c0, c1, c2, c3]
  ring

theorem nat_big (x : ℝ) : ∀ᶠ n : ℕ in atTop, x < n := tendsto_natCast_atTop_atTop.eventually_gt_atTop x

end PT4.Dm.W
