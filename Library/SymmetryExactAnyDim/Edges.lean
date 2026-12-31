/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

The state and the frame at an edge (Lemma 4).
WORDS. F = the space of the affine functions; H k (k in the finite set K), one, tau is a basis of F (H k: the facets through the edge l; tau has the values -1, 1 at its ends). `Ecut a u r` = sum_k a r k H k - ep (1 + ka u r tau): the cut number r with the slope u r. A : F -> F is linear and injective, it keeps the line of each H k (positive factor) and takes the line of the cut r with the slope u r to the line of the cut r with the slope u' r.
Modulo the H k let A 1 = p + q tau, A tau = r + s tau. The cuts give (q + ka u s) = ka u' (p + ka u r) for each pair (u, u'). u = u' = 0: q = 0. So s u = u' (p + ka r u). For (x/2, x'/2) and (x, x'): x' r x = 0. x' = 0 gives s = 0, then A tau is a combination of the H k, against injectivity. So r = 0 and s u = p u' for all cuts, with p, s /= 0. The coefficient of H k: (al_k - p) a^r_k = ep (m_k + ka u_r n_k). For the slopes 0, x/2, x the combination 1, -2, 1 gives (al_k - p)(a^1_k - 2 a^2_k + a^3_k) = 0, so al_k = p, and then m_k = n_k = 0. So A = p on the H k and on 1, and A tau = s tau (`edge_core`).
(F) x = x' = 1: s = p, so u = u' for all cuts and A = p. (M) x^3 -> x'^3: p x' x^2 = p x'^3, so x' = x or x' = -x, and s = p or s = -p. In the second case A = p s', where s' is the reflection: it fixes the H k and 1, and takes tau to -tau.

Notes on the statements. No determinant is used. No cited theorem. The second case for the mirror edge is true, so it cannot be excluded at the edge.

=== STATEMENTS
* Ecut : The state and the frame at an edge (Lemma 4). WORDS: F = the space of the affine functions; H k (k in the finite set K), one, tau is a basis of F (H k: the facets through the edge l; tau has the values -1, 1 at its ends). `Ecut a u r` = sum_k a r k H k - ep (1 + ka u r tau): the cut number r with the slope u r. A : F -> F is linear and injective, it keeps the line of each H k (positive factor) and takes the line of the cut r with the slope u r to the line of the cut r with the slope u' r.
* edge_mirror : (M) A MIRROR EDGE: o = the odd parts, e = the even parts of the points y', y''; some o i is not 0 at y'
-/

/-! # Symmetry exact any dim: edges

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Syd

section

variable {F K R : Type} [AddCommGroup F] [Module ℝ F] [Fintype K] (b : Basis (K ⊕ Bool) ℝ F) (a : R → K → ℝ) (ep ka : ℝ)

/-- the cut number r with the slope u r -/
noncomputable def Ecut (u : R → ℝ) (r : R) : F := ∑ k, a r k • b (.inl k) - ep • (b (.inr false) + (ka * u r) • b (.inr true))

theorem ecut_H (u : R → ℝ) (r : R) (k : K) : b.repr (Ecut b a ep ka u r) (.inl k) = a r k := by
  classical
  simp [Ecut, map_sum, Finsupp.single_apply]

theorem ecut_one (u : R → ℝ) (r : R) : b.repr (Ecut b a ep ka u r) (.inr false) = -ep := by
  classical
  simp [Ecut, map_sum]

theorem ecut_tau (u : R → ℝ) (r : R) : b.repr (Ecut b a ep ka u r) (.inr true) = -(ep * (ka * u r)) := by
  classical
  simp [Ecut, map_sum]

variable {b a ep ka}

theorem edge_core [Nonempty K] (hep : ep ≠ 0) (hka : ka ≠ 0) {A : F →ₗ[ℝ] F} (hA : Function.Injective A) {u u' : R → ℝ} (hH : ∀ k, ∃ α : ℝ, 0 < α ∧ A (b (.inl k)) = α • b (.inl k))
    (hE : ∀ r, ∃ β : ℝ, 0 < β ∧ A (Ecut b a ep ka u r) = β • Ecut b a ep ka u' r) {r1 r2 r3 : R} {x x' : ℝ} (h1 : u r1 = 0) (h1' : u' r1 = 0) (h2 : u r2 = x / 2) (h2' : u' r2 = x' / 2) (h3 : u r3 = x) (h3' : u' r3 = x') (hx : x ≠ 0)
    (gen : ∀ k, a r1 k - 2 * a r2 k + a r3 k ≠ 0) :
    ∃ p s : ℝ, 0 < p ∧ s ≠ 0 ∧ (∀ k, A (b (.inl k)) = p • b (.inl k)) ∧ A (b (.inr false)) = p • b (.inr false) ∧ A (b (.inr true)) = s • b (.inr true) ∧ x' ≠ 0 ∧ ∀ r, s * u r = p * u' r := by
  classical
  choose α α0 hα using hH
  choose β β0 hβ using hE
  obtain ⟨M, hM⟩ : ∃ M : (K ⊕ Bool) → ℝ, M = b.repr (A (b (.inr false))) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : (K ⊕ Bool) → ℝ, T = b.repr (A (b (.inr true))) := ⟨_, rfl⟩
  have AE : ∀ r, A (Ecut b a ep ka u r) = ∑ k, (a r k * α k) • b (.inl k) - ep • (A (b (.inr false)) + (ka * u r) • A (b (.inr true))) := fun r => by
    simp only [Ecut, map_sub, map_sum, map_smul, map_add, hα, smul_smul]
  have cH : ∀ r k, a r k * α k - ep * (M (.inl k) + ka * u r * T (.inl k)) = β r * a r k := fun r k => by
    have := congrArg (fun z => b.repr z (.inl k)) ((AE r).symm.trans (hβ r))
    simp only [map_smul, Finsupp.smul_apply, ecut_H, smul_eq_mul] at this
    rw [← this, hM, hT]
    simp [map_sum, Finsupp.single_apply]
    ring
  have cO : ∀ r, -(ep * (M (.inr false) + ka * u r * T (.inr false))) = β r * -ep := fun r => by
    have := congrArg (fun z => b.repr z (.inr false)) ((AE r).symm.trans (hβ r))
    simp only [map_smul, Finsupp.smul_apply, ecut_one, smul_eq_mul] at this
    rw [← this, hM, hT]
    simp [map_sum]
    ring
  have cT : ∀ r, -(ep * (M (.inr true) + ka * u r * T (.inr true))) = β r * -(ep * (ka * u' r)) := fun r => by
    have := congrArg (fun z => b.repr z (.inr true)) ((AE r).symm.trans (hβ r))
    simp only [map_smul, Finsupp.smul_apply, ecut_tau, smul_eq_mul] at this
    rw [← this, hM, hT]
    simp [map_sum]
    ring
  obtain ⟨p, hp⟩ : ∃ p, p = M (.inr false) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = M (.inr true) := ⟨_, rfl⟩
  obtain ⟨r0, hr0⟩ : ∃ r0, r0 = T (.inr false) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = T (.inr true) := ⟨_, rfl⟩
  simp only [← hp, ← hr0] at cO
  simp only [← hq, ← hs] at cT
  have bv : ∀ r, β r = p + ka * u r * r0 := fun r => mul_left_cancel₀ hep (by linear_combination cO r)
  have q0 : q = 0 := by
    have := cT r1
    rw [h1, h1'] at this
    exact mul_left_cancel₀ hep (by linear_combination -this)
  have main : ∀ r, s * u r = u' r * (p + ka * u r * r0) := fun r => by
    have := cT r
    rw [bv, q0] at this
    exact mul_left_cancel₀ hep (mul_left_cancel₀ hka (by linear_combination -this))
  -- s is not 0
  have s0 : s ≠ 0 := fun e => by
    -- the vector tau - sum T_k/al_k H_k - (r0/p) (..) : use the dimension count through injectivity
    have r1' : r0 = 0 ∨ p = 0 ∨ r0 ≠ 0 := by tauto
    have hx' : x' = 0 ∨ r0 = 0 := by
      have m2 := main r2; have m3 := main r3
      rw [h2, h2', e] at m2; rw [h3, h3', e] at m3
      have : x' * (ka * x * r0) = 0 := by linear_combination 4 * m2 - 2 * m3
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl h
      · right
        rcases mul_eq_zero.1 h with h | h
        · exact absurd h (mul_ne_zero hka hx)
        · exact h
    -- A maps one and tau to the span of the H k and one
    have tz : b.repr (A (b (.inr true))) (.inr true) = 0 := by rw [← hT, ← hs, e]
    have oz : b.repr (A (b (.inr false))) (.inr true) = 0 := by rw [← hM, ← hq, q0]
    have all : ∀ z, b.repr (A z) (.inr true) = 0 := fun z => by
      have : (b.coord (.inr true)) ∘ₗ A = 0 := b.ext fun i => by
        rcases i with k | (_ | _)
        · show b.repr (A (b (.inl k))) (.inr true) = 0
          rw [hα]; simp
        · exact oz
        · exact tz
      exact LinearMap.congr_fun this z
    have fd : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
    obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.1 hA) (b (.inr true))
    have := all z
    rw [hz] at this; simp at this
  have m2 := main r2; have m3 := main r3
  rw [h2, h2'] at m2; rw [h3, h3'] at m3
  have xr : x' * (ka * x * r0) = 0 := by linear_combination 4 * m2 - 2 * m3
  have x'0 : x' ≠ 0 := fun e => by
    rw [e, zero_mul] at m3; exact (mul_ne_zero s0 hx) m3
  have r00 : r0 = 0 := ((mul_eq_zero.1 xr).resolve_left x'0 |> mul_eq_zero.1).resolve_left (mul_ne_zero hka hx)
  have bp : ∀ r, β r = p := fun r => by rw [bv, r00]; ring
  have p0 : 0 < p := bp r1 ▸ β0 r1
  have key : ∀ k, α k = p ∧ M (.inl k) = 0 ∧ T (.inl k) = 0 := fun k => by
    have e1 := cH r1 k; have e2 := cH r2 k; have e3 := cH r3 k
    rw [bp, h1] at e1; rw [bp, h2] at e2; rw [bp, h3] at e3
    have al : α k = p := by
      have : (α k - p) * (a r1 k - 2 * a r2 k + a r3 k) = 0 := by linear_combination e1 - 2 * e2 + e3
      have := (mul_eq_zero.1 this).resolve_right (gen k); linarith
    rw [al] at e1 e3
    have m : M (.inl k) = 0 := mul_left_cancel₀ hep (by linear_combination -e1)
    rw [m] at e3
    refine ⟨al, m, mul_left_cancel₀ (mul_ne_zero hep (mul_ne_zero hka hx)) (by linear_combination -e3)⟩
  refine ⟨p, s, p0, s0, fun k => by rw [hα, (key k).1], ?_, ?_, x'0, fun r => by rw [main, r00]; ring⟩
  · refine b.repr.injective (Finsupp.ext fun i => ?_)
    rw [← hM]
    rcases i with k | (_ | _)
    · rw [(key k).2.1]; simp
    · rw [← hp]; simp
    · rw [← hq, q0]; simp
  · refine b.repr.injective (Finsupp.ext fun i => ?_)
    rw [← hT]
    rcases i with k | (_ | _)
    · rw [(key k).2.2]; simp
    · rw [← hr0, r00]; simp
    · rw [← hs]; simp

/-- the reflection of the edge: it fixes the H k and 1, and it takes tau to -tau -/
noncomputable def flp (b : Basis (K ⊕ Bool) ℝ F) : F →ₗ[ℝ] F := b.constr ℝ fun i => match i with
  | .inl k => b (.inl k)
  | .inr false => b (.inr false)
  | .inr true => - b (.inr true)

/-- (M) A MIRROR EDGE: o = the odd parts, e = the even parts of the points y', y''; some o i is not 0 at y' -/
theorem edge_mirror [Nonempty K] {n : Type} (hep : ep ≠ 0) (hka : ka ≠ 0) {A : F →ₗ[ℝ] F} (hA : Function.Injective A) {u u' : R → ℝ} (hH : ∀ k, ∃ α : ℝ, 0 < α ∧ A (b (.inl k)) = α • b (.inl k))
    (hE : ∀ r, ∃ β : ℝ, 0 < β ∧ A (Ecut b a ep ka u r) = β • Ecut b a ep ka u' r) {o o' e e' : n → ℝ} {z : R} {hf id' cu : n → R} {pr : n → n → R} (h0 : u z = 0) (h0' : u' z = 0)
    (h1 : ∀ i, u (hf i) = o i / 2) (h1' : ∀ i, u' (hf i) = o' i / 2) (h2 : ∀ i, u (id' i) = o i) (h2' : ∀ i, u' (id' i) = o' i) (h3 : ∀ i, u (cu i) = o i ^ 3) (h3' : ∀ i, u' (cu i) = o' i ^ 3)
    (h4 : ∀ i j, u (pr i j) = o i * e j) (h4' : ∀ i j, u' (pr i j) = o' i * e' j) (gen : ∀ i k, a z k - 2 * a (hf i) k + a (id' i) k ≠ 0) (ne : ∃ i, o i ≠ 0) :
    e' = e ∧ ∃ c : ℝ, 0 < c ∧ ((o' = o ∧ A = c • LinearMap.id) ∨ (o' = -o ∧ A = c • flp b)) := by
  obtain ⟨i, hi⟩ := ne
  obtain ⟨p, s, p0, s0, e1, e2, e3, x0, e4⟩ := edge_core hep hka hA hH hE h0 h0' (h1 i) (h1' i) (h2 i) (h2' i) hi (gen i)
  have g1 : ∀ j, s * o j = p * o' j := fun j => by have := e4 (id' j); rwa [h2, h2'] at this
  have g2 := e4 (cu i); rw [h3, h3'] at g2
  have sq : s ^ 2 = p ^ 2 := by
    have h : p ^ 2 * (s * o i ^ 3) = s ^ 3 * o i ^ 3 := by
      calc p ^ 2 * (s * o i ^ 3) = p ^ 2 * (p * o' i ^ 3) := by rw [g2]
        _ = (p * o' i) ^ 3 := by ring
        _ = (s * o i) ^ 3 := by rw [g1]
        _ = _ := by ring
    have h' : (s * o i ^ 3) * (s ^ 2 - p ^ 2) = 0 := by linear_combination -h
    have := (mul_eq_zero.1 h').resolve_left (mul_ne_zero s0 (pow_ne_zero 3 hi)); linarith
  have ee : e' = e := funext fun j => by
    have := e4 (pr i j); rw [h4, h4'] at this
    have h : (s * o i) * (e' j - e j) = 0 := by
      have g := g1 i
      linear_combination (e' j) * g - this
    have := (mul_eq_zero.1 h).resolve_left (mul_ne_zero s0 hi); linarith
  refine ⟨ee, p, p0, ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 sq with sp | sp
  · left
    refine ⟨funext fun j => ?_, b.ext fun t => ?_⟩
    · have := g1 j; rw [sp] at this; exact (mul_left_cancel₀ p0.ne' this).symm
    · rcases t with k | (_ | _)
      · exact e1 k
      · exact e2
      · rw [e3, sp]; rfl
  · right
    refine ⟨funext fun j => ?_, b.ext fun t => ?_⟩
    · have := g1 j; rw [sp] at this
      show o' j = -o j
      exact mul_left_cancel₀ p0.ne' (by linear_combination -this)
    · rcases t with k | (_ | _)
      · rw [e1, LinearMap.smul_apply, flp, Basis.constr_basis]
      · rw [e2, LinearMap.smul_apply, flp, Basis.constr_basis]
      · rw [e3, sp, LinearMap.smul_apply, flp, Basis.constr_basis, smul_neg, neg_smul]

end

end PT4.Syd
