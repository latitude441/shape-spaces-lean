/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Classes.NlPlane

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The planar step of "classes without names", with the numbers of the affine map. An affine map of the pairs (product, sum) of the sides that carries the sides of one column list into those of another one, one to one, is the identity (then X = X') or the map of the reflection x -> L - x (then L - x is in X' for each x in X).
qq^2 - 4 pp is the square of the width of a side: 1 between consecutive integers, at most 1 on all sides but the closing side, L^2 there. At least five sides of width 1 go to sides of width 1; this is an equation of degree 4 in x, so B1 = 0, A1 = B2^2, A2 = B0 B2/2, 4 A0 = B0^2 + B2^2 - 1. So the closing side goes to itself, L = B0 + B2 L and B2 = 1 or -1.

=== STATEMENTS
* plane3 : Two finite sets X, X' of the same number of real numbers between 0 and an integer L >= 2, none of them an integer, are given, and for each the list of the columns: these numbers and the integers 0 .. L in their order, n columns with n >= 2|X| + 2|X'| + 7. A side is a pair of neighbouring columns, or the closing pair 0, L; it has a product p and a sum q. If an affine map (p, q) -> (A0 + A1 p + A2 q, B0 + B1 p + B2 q) with (A1, B1) not (0, 0) carries the sides of the first list into those of the second list, one to one, then (`plane3`) either it is the identity and X = X', or it is (p, q) -> (L^2 + p - L q, 2 L - q), the map of the reflection x -> L - x, and L - x is in X' for each x in X.
-/

/-! # Restrict no names: plane

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Arith PT4.Nls

namespace PT4.Ng

section

variable {n : ℕ} {L : ℝ} {X X' : Finset ℝ} {f f' : ℕ → ℝ}

/-- THE PLANAR STEP, both cases, with the numbers of the affine map -/
theorem plane3 (h : Colu n L X f) (h' : Colu n L X' f') (hL : 2 ≤ L) (hc : X.card = X'.card)
    (big : 2 * X.card + 2 * X'.card + 7 ≤ n) (τ : ℕ → ℕ) (hτ : ∀ t, t < n → τ t < n) (inj : ∀ t t', t < n → t' < n → τ t = τ t' → t = t')
    {A0 A1 A2 B0 B1 B2 : ℝ} (nz : ¬ (A1 = 0 ∧ B1 = 0))
    (H : ∀ t, t < n → pp n f' (τ t) = A0 + A1 * pp n f t + A2 * qq n f t ∧ qq n f' (τ t) = B0 + B1 * pp n f t + B2 * qq n f t) :
    (A0 = 0 ∧ A1 = 1 ∧ A2 = 0 ∧ B0 = 0 ∧ B1 = 0 ∧ B2 = 1 ∧ X = X') ∨ (A0 = L ^ 2 ∧ A1 = 1 ∧ A2 = -L ∧ B0 = 2 * L ∧ B1 = 0 ∧ B2 = -1 ∧ ∀ x ∈ X, L - x ∈ X') := by
  classical
  -- at least five clean sides with a clean image
  let S := (Finset.range n).filter fun t => Cl n f t ∧ Cl n f' (τ t)
  have cS : 5 ≤ S.card := by
    have u : Finset.range n ⊆ S ∪ (((Finset.range n).filter fun t => ¬ Cl n f t) ∪ ((Finset.range n).filter fun t => ¬ Cl n f' (τ t))) := by
      intro t ht
      simp only [S, Finset.mem_union, Finset.mem_filter]
      by_cases a : Cl n f t <;> by_cases b : Cl n f' (τ t) <;> simp [a, b, ht] <;> exact Finset.mem_range.1 ht
    have k := Finset.card_le_card u
    have k1 := Finset.card_union_le S (((Finset.range n).filter fun t => ¬ Cl n f t) ∪ ((Finset.range n).filter fun t => ¬ Cl n f' (τ t)))
    have k2 := Finset.card_union_le ((Finset.range n).filter fun t => ¬ Cl n f t) ((Finset.range n).filter fun t => ¬ Cl n f' (τ t))
    have k3 := ncl h
    have k4 := ncl h'
    have k5 : ((Finset.range n).filter fun t => ¬ Cl n f' (τ t)).card ≤ ((Finset.range n).filter fun t => ¬ Cl n f' t).card :=
      Finset.card_le_card_of_injOn τ (fun t ht => by
        have a := Finset.mem_filter.1 ht
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hτ t (Finset.mem_range.1 a.1)), a.2⟩) (fun a ha b hb e =>
        inj a b (Finset.mem_range.1 (Finset.mem_filter.1 ha).1) (Finset.mem_range.1 (Finset.mem_filter.1 hb).1) e)
    rw [Finset.card_range] at k
    omega
  have eqs := quart (a4 := B1 ^ 2) (a3 := 2 * B1 * (B1 + 2 * B2)) (a2 := (B1 + 2 * B2) ^ 2 + 2 * B1 * (B0 + B2) - 4 * A1) (a1 := 2 * (B1 + 2 * B2) * (B0 + B2) - 4 * A1 - 8 * A2)
    (a0 := (B0 + B2) ^ 2 - 4 * A0 - 4 * A2 - 1) (S.image f) (by
      rw [Finset.card_image_of_injOn]
      · exact cS
      · intro a ha b hb e
        exact h.inj (Finset.mem_range.1 (Finset.mem_filter.1 ha).1) (Finset.mem_range.1 (Finset.mem_filter.1 hb).1) e) (by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨a, ⟨b1, b2⟩, d1, d2⟩ := Finset.mem_filter.1 ht
      obtain ⟨k1, k2⟩ := H t (Finset.mem_range.1 a)
      simp only [pp, qq, if_pos b1, if_pos d1, b2, d2] at k1 k2
      have e : (f' (τ t) + (f' (τ t) + 1)) ^ 2 - 4 * (f' (τ t) * (f' (τ t) + 1)) = 1 := by ring
      rw [k1, k2] at e
      linear_combination e)
  obtain ⟨e4, -, e2, e1, e0⟩ := eqs
  have B1z : B1 = 0 := by simpa using e4
  subst B1z
  have A1e : A1 = B2 ^ 2 := by linear_combination -(1 / 4) * e2
  have A2e : A2 = B0 * B2 / 2 := by linear_combination -(1 / 8) * e1 - (1 / 2) * A1e
  have A0e : 4 * A0 = B0 ^ 2 + B2 ^ 2 - 1 := by linear_combination -e0 - 4 * A2e
  have Bn : B2 ≠ 0 := fun k => nz ⟨by rw [A1e, k]; ring, rfl⟩
  have disc : ∀ t, t < n → qq n f' (τ t) ^ 2 - 4 * pp n f' (τ t) = B2 ^ 2 * (qq n f t ^ 2 - 4 * pp n f t - 1) + 1 := by
    intro t ht
    obtain ⟨k1, k2⟩ := H t ht
    rw [k1, k2, A1e, A2e]
    linear_combination -A0e
  -- the closing side
  have hn : n - 1 < n := by omega
  have cl : pp n f (n - 1) = 0 ∧ qq n f (n - 1) = L := by
    simp only [pp, qq, if_neg (show ¬ n - 1 + 1 < n by omega), h.zero, h.last]; constructor <;> ring
  have sm : ∀ t, t + 1 < n → qq n f' t ^ 2 - 4 * pp n f' t ≤ 1 := by
    intro t ht
    simp only [pp, qq, if_pos ht]
    have a := h'.step t ht
    have b := h'.mono t (t + 1) (by omega) ht
    nlinarith
  have sq : 0 < B2 ^ 2 := by positivity
  have L1 : 0 < L ^ 2 - 1 := by nlinarith
  have cl' : τ (n - 1) + 1 = n := by
    have a := hτ _ hn
    by_contra q
    have b := sm (τ (n - 1)) (by omega)
    rw [disc _ hn, cl.1, cl.2] at b
    have := mul_pos sq L1
    nlinarith
  have im : pp n f' (τ (n - 1)) = 0 ∧ qq n f' (τ (n - 1)) = L := by
    have e : τ (n - 1) = n - 1 := by omega
    rw [e]
    simp only [pp, qq, if_neg (show ¬ n - 1 + 1 < n by omega), h'.zero, h'.last]; constructor <;> ring
  have q1 := (H _ hn).2
  have d1 := disc _ hn
  rw [cl.1, cl.2, im.2] at q1
  rw [cl.1, cl.2, im.1, im.2] at d1
  have B2s : B2 = 1 ∨ B2 = -1 := by
    have : (B2 - 1) * (B2 + 1) = 0 := by
      have k : (B2 ^ 2 - 1) * (L ^ 2 - 1) = 0 := by linear_combination -d1
      rcases mul_eq_zero.1 k with k | k
      · linear_combination k
      · exact absurd k L1.ne'
    rcases mul_eq_zero.1 this with k | k
    · left; linarith
    · right; linarith
  -- the sides at the numbers of X
  have loc : ∀ x ∈ X, ∃ t, t + 1 < n ∧ f t = x ∧ τ t + 1 < n := by
    intro x hx
    obtain ⟨t, a, b⟩ := h.surj x hx
    have t1 : t + 1 < n := by
      by_contra q
      have : t = n - 1 := by omega
      rw [this, h.last] at b
      exact absurd b (h.bd x hx).2.ne'
    refine ⟨t, t1, b, ?_⟩
    have := hτ t a
    by_contra q
    have e : τ t = τ (n - 1) := by omega
    have := inj _ _ a hn e
    omega
  rcases B2s with rfl | rfl
  · left
    refine ⟨by rw [show B0 = 0 by linarith] at A0e; linarith, by rw [A1e]; norm_num, by rw [A2e, show B0 = 0 by linarith]; norm_num, by linarith, rfl, rfl, ?_⟩
    apply Finset.eq_of_subset_of_card_le _ hc.ge
    intro x hx
    obtain ⟨t, t1, rfl, t2⟩ := loc x hx
    have u := h.mono t (t + 1) (by omega) t1
    have u' := h'.mono (τ t) (τ t + 1) (by omega) t2
    obtain ⟨k1, k2⟩ := H t (by omega)
    simp only [pp, qq, if_pos t1, if_pos t2] at k1 k2
    have B0z : B0 = 0 := by linarith
    subst B0z
    have A0z : A0 = 0 := by linarith
    rw [A0z, A1e, A2e] at k1
    have e : (f' (τ t) - f t) * (f' (τ t) - f (t + 1)) = 0 := by
      linear_combination f' (τ t) * k2 - k1
    have e' : f' (τ t) = f t := by
      rcases mul_eq_zero.1 e with k | k
      · linarith
      · nlinarith
    rcases h'.mem (τ t) (by omega) with k | ⟨k, hk⟩
    · rw [e'] at k; exact k
    · exact absurd (e'.symm.trans hk) (by exact_mod_cast h.nint _ hx k)
  · right
    refine ⟨by rw [show B0 = 2 * L by linarith] at A0e; linarith, by rw [A1e]; norm_num, by rw [A2e, show B0 = 2 * L by linarith]; ring, by linarith, rfl, rfl, ?_⟩
    intro x hx
    obtain ⟨t, t1, rfl, t2⟩ := loc x hx
    have u := h.mono t (t + 1) (by omega) t1
    have u' := h'.mono (τ t) (τ t + 1) (by omega) t2
    obtain ⟨k1, k2⟩ := H t (by omega)
    simp only [pp, qq, if_pos t1, if_pos t2] at k1 k2
    have B0z : B0 = 2 * L := by linarith
    subst B0z
    have A0z : A0 = L ^ 2 := by linarith
    rw [A0z, A1e, A2e] at k1
    have e : (f' (τ t + 1) - (L - f t)) * (f' (τ t + 1) - (L - f (t + 1))) = 0 := by
      linear_combination f' (τ t + 1) * k2 - k1
    have e' : f' (τ t + 1) = L - f t := by
      rcases mul_eq_zero.1 e with k | k
      · linarith
      · nlinarith
    rcases h'.mem (τ t + 1) t2 with k | ⟨k, hk⟩
    · rw [e'] at k; exact k
    · exfalso
      obtain ⟨l, hl⟩ := h.int
      refine h.nint _ hx ((l : ℤ) - k) ?_
      push_cast
      linarith

end

end PT4.Ng
