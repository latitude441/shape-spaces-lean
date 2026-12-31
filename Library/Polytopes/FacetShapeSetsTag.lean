/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SemialgProj.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Semialgebraic sets of realizations, and the union trick with a rational tag.
(tag) q_i(t) = product of (t - k), k /= i. The system: product of all (t - k) = 0; f q_i(t) = 0 for the equations f of B_i; g q_i(t)^2 + (t - i)^2 > 0 for the inequalities g of B_i. At t = i it says x in B_i, because q_i(i) /= 0, and q_k(i) = 0, (i - k)^2 > 0 for k /= i. This is the proof of `union_proj`; the statement there does not say that t is a natural number, and the fields need it. (full) The coordinates of the values of a regular map are a semialgebraic set (Tarski and Seidenberg, `range_reg`); "w is a projective image of v" is semialgebraic (`proj_sa`); project v away.

Notes on the statements. SemiAlg, Basic, Reg, Real, Cls, cl, IsProjIso are the definitions, imported. No cited theorem, no hypothesis.

=== STATEMENTS
* union_tag, sa_tag : One basic set for a finite union. If B_0, .., B_(m-1) are basic sets over Q in R^n, then the set of all (x, t) with t = i and x in B_i for some i is ONE basic set over Q in R^(n+1) (`union_tag`). So each semialgebraic set over Q is the projection of a basic set in which each point x of the set has a preimage (x, t) with t a natural number (`sa_tag`).
-/

/-! # Polytopes: facet shape sets tag

An extract: this file holds only a part of the declarations of a larger file. -/

open MvPolynomial Module

namespace PT4.Fc.Fac

open PT4.G PT4.Sa

/-- THE UNION TRICK: finitely many basic sets, side by side, are one basic set -/
theorem union_tag {ν : Type} {m : ℕ} (B : Fin m → Set (ν → ℝ)) (hB : ∀ i, Basic (B i)) : Basic {x : Option ν → ℝ | ∃ i : Fin m, x none = (i : ℕ) ∧ (fun j => x (some j)) ∈ B i} := by
  classical
  choose E P hEP using hB
  let t : MvPolynomial (Option ν) ℚ := X none
  let L : Fin m → MvPolynomial (Option ν) ℚ := fun i => t - C ((i : ℕ) : ℚ)
  let q : Fin m → MvPolynomial (Option ν) ℚ := fun i => ∏ k ∈ Finset.univ.erase i, L k
  let up : MvPolynomial ν ℚ → MvPolynomial (Option ν) ℚ := rename some
  have eL : ∀ (x : Option ν → ℝ) i, aeval x (L i) = x none - (i : ℕ) := fun x i => by simp [L, t]
  have eU : ∀ (x : Option ν → ℝ) f, aeval x (up f) = aeval (fun i => x (some i)) f := fun x f => by simp only [up, aeval_rename]; rfl
  have q0 : ∀ (x : Option ν → ℝ) (i k : Fin m), k ≠ i → x none = (k : ℕ) → aeval x (q i) = 0 := fun x i k hk h => by
    simp only [q, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩) (by rw [eL, h, sub_self])
  have q1 : ∀ (x : Option ν → ℝ) (i : Fin m), x none = (i : ℕ) → aeval x (q i) ≠ 0 := fun x i h => by
    simp only [q, map_prod]
    refine Finset.prod_ne_zero_iff.2 fun k hk => ?_
    rw [eL, h, sub_ne_zero]
    exact fun h' => (Finset.mem_erase.1 hk).1 (Fin.ext (by exact_mod_cast h'.symm))
  refine ⟨insert (∏ i, L i) (Finset.univ.biUnion fun i => (E i).image fun f => up f * q i), Finset.univ.biUnion fun i => (P i).image fun g => up g * q i ^ 2 + L i ^ 2, ?_⟩
  have key : ∀ (x : Option ν → ℝ) (i : Fin m), x none = (i : ℕ) →
      (((∀ f ∈ insert (∏ i, L i) (Finset.univ.biUnion fun i => (E i).image fun f => up f * q i), aeval x f = 0) ∧
        ∀ g ∈ Finset.univ.biUnion fun i => (P i).image fun g => up g * q i ^ 2 + L i ^ 2, 0 < aeval x g) ↔ (fun j => x (some j)) ∈ B i) := fun x i hx => by
    rw [hEP i]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun f hf => ?_, fun g hg => ?_⟩
      · have := h1 (up f * q i) (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hf⟩))
        rw [map_mul, eU] at this
        exact (mul_eq_zero.1 this).resolve_right (q1 x i hx)
      · have := h2 (up g * q i ^ 2 + L i ^ 2) (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_image.2 ⟨g, hg, rfl⟩⟩)
        rw [map_add, map_mul, map_pow, map_pow, eU, eL, hx, sub_self, zero_pow two_ne_zero, add_zero] at this
        exact pos_of_mul_pos_left this (sq_nonneg _)
    · rintro ⟨h1, h2⟩
      refine ⟨fun f hf => ?_, fun g hg => ?_⟩
      · rcases Finset.mem_insert.1 hf with rfl | hf
        · rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [eL, hx, sub_self])
        · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hf
          obtain ⟨f, hf', rfl⟩ := Finset.mem_image.1 hk
          rw [map_mul]
          by_cases e : i = k
          · subst e; rw [eU, h1 f hf', zero_mul]
          · rw [q0 x k i e hx, mul_zero]
      · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hg
        obtain ⟨g, hg', rfl⟩ := Finset.mem_image.1 hk
        rw [map_add, map_mul, map_pow, map_pow, eL]
        by_cases e : i = k
        · subst e
          rw [eU, hx, sub_self, zero_pow two_ne_zero, add_zero]
          exact mul_pos (h2 g hg') (sq_pos_of_ne_zero (q1 x i hx))
        · rw [q0 x k i e hx, hx, zero_pow two_ne_zero, mul_zero, zero_add]
          refine lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 fun h' => e (Fin.ext (by exact_mod_cast h')))))
  ext x
  constructor
  · rintro ⟨i, hx, hi⟩
    exact (key x i hx).2 hi
  · intro hy
    have h0 := hy.1 (∏ i, L i) (Finset.mem_insert_self _ _)
    rw [map_prod] at h0
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h0
    rw [eL, sub_eq_zero] at hi
    exact ⟨i, hi, (key x i hi).1 hy⟩

/-- a semialgebraic set is the projection of ONE basic set, and each point has a preimage whose new coordinate is a natural number -/
theorem sa_tag {ν : Type} {S : Set (ν → ℝ)} (h : SemiAlg S) : ∃ T : Set (Option ν → ℝ), Basic T ∧ (∀ x ∈ T, (fun i => x (some i)) ∈ S) ∧ ∀ x ∈ S, ∃ y ∈ T, (∀ i, y (some i) = x i) ∧ ∃ n : ℕ, y none = n := by
  obtain ⟨F, hF, hB, rfl⟩ := h
  obtain ⟨m, f, -, rfl⟩ := hF.fin_param
  refine ⟨_, union_tag f fun i => hB _ ⟨i, rfl⟩, ?_, ?_⟩
  · rintro x ⟨i, -, hi⟩; exact ⟨_, ⟨i, rfl⟩, hi⟩
  · rintro x ⟨_, ⟨i, rfl⟩, hx⟩
    exact ⟨fun o => o.elim ((i : ℕ) : ℝ) x, ⟨i, rfl, hx⟩, fun _ => rfl, i, rfl⟩

end PT4.Fc.Fac
