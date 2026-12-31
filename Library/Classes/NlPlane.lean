/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Classes.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The planar step of "exactly k classes without names".
Columns f 0 < f 1 < .. < f (n-1): the integers 0, .., L and a finite set X of non-integers. The side number t of the polygon with the vertices (f t, (f t)^2) has the product `pp` and the sum `qq` of its two columns; the last side is the closing side {L, 0}. `plane`: let (pp, qq) of the first column list go by ONE affine map of the plane into (pp', qq') of a second list, with any injective map of the numbers of the sides. If n is large against |X| + |X'| and all of X, X' is in the left half 2x < L, then X = X'.
The number qq^2 - 4 pp is the square of the difference of the two columns: 1 for a side between consecutive integers x, x+1, at most 1 for each side that is not the closing side, L^2 for the closing side. At most 2|X|+1 sides are not between consecutive integers. So at least 5 sides between consecutive integers x, x+1 have an image with qq'^2 - 4 pp' = 1. This is a polynomial equation of degree 4 in x with 5 roots, so its coefficients are 0: B1 = 0, A1 = B2^2, A2 = B0 B2 / 2, 4 A0 = B0^2 + B2^2 - 1. Hence qq'^2 - 4pp' = B2^2 (qq^2 - 4pp - 1) + 1 for each side. The affine map is not constant in pp, so B2 is not 0, and the closing side has an image with a value > 1, that is, the closing side. So B2 = 1 or B2 = -1. If B2 = 1, the map is the identity, and each x in X is a column of the second list. If B2 = -1, the map is x -> L - x on the columns; for x in X the number L - x is a column of the second list and not an integer, so it is in X', and x and L - x are both < L/2, a contradiction.

=== STATEMENTS
* pp, qq, ep, side_eq, Colu, Cl, ncl, quart, plane, colu : Their vertices are vectors of R^5: column sides (sides of a polygon with the vertices (x, x^2), x in a list of columns: the integers 0, .., L = N1 + 100 and a finite set X of non-integers), row sides (the same for the integers 0, .., M1 + 100), caps C0 (functions la (x-c)^2 + mu (z-d)^2 - rho from a list `cap0` with names d in `Ix0`) and finitely many caps of a system. A cap is a column cap if it is cdom t s, cD i or cX i. A list of columns f of length n with the last value L and the set X of non-integers has the properties `Colu`. The side t < n - 1 has the columns f(t), f(t+1), the last side has f(n-1), f(0); pp and qq are the product and the sum of the two columns of a side.
-/

/-! # Classes: nl plane

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Nls

export PT4.Arith (Good)

end PT4.Nls

open PT4.Arith

namespace PT4.Nls

/-- product of the two columns of the side t (cyclic) -/
noncomputable def pp (n : ℕ) (f : ℕ → ℝ) (t : ℕ) : ℝ := if t + 1 < n then f t * f (t + 1) else f t * f 0

/-- sum of the two columns of the side t (cyclic) -/
noncomputable def qq (n : ℕ) (f : ℕ → ℝ) (t : ℕ) : ℝ := if t + 1 < n then f t + f (t + 1) else f t + f 0

/-- the sign of the side vector -/
noncomputable def ep (n t : ℕ) : ℝ := if t + 1 < n then 1 else -1

theorem ep_sq (n t : ℕ) : ep n t = 1 ∨ ep n t = -1 := by unfold ep; split_ifs <;> simp

theorem side_eq (n : ℕ) (f : ℕ → ℝ) (t : ℕ) : side n f t = ![ep n t * pp n f t, -(ep n t * qq n f t), ep n t] := by
  unfold side ep pp qq
  split_ifs <;> (ext i; fin_cases i <;> simp <;> try ring)

/-- a list of columns: the integers 0, .., L and the non-integers X -/
structure Colu (n : ℕ) (L : ℝ) (X : Finset ℝ) (f : ℕ → ℝ) : Prop where
  mono : ∀ t t', t < t' → t' < n → f t < f t'
  zero : f 0 = 0
  last : f (n - 1) = L
  int : ∃ l : ℕ, L = l
  step : ∀ t, t + 1 < n → f (t + 1) ≤ f t + 1
  clean : ∀ t, t + 1 < n → f t ∉ X → f (t + 1) ∉ X → f (t + 1) = f t + 1
  mem : ∀ t, t < n → f t ∈ X ∨ ∃ k : ℕ, f t = k
  surj : ∀ x ∈ X, ∃ t, t < n ∧ f t = x
  bd : ∀ x ∈ X, 0 < x ∧ x < L
  nint : ∀ x ∈ X, ∀ k : ℤ, x ≠ k

section

variable {n : ℕ} {L : ℝ} {X X' : Finset ℝ} {f f' : ℕ → ℝ}

theorem Colu.inj (h : Colu n L X f) {t t' : ℕ} (a : t < n) (b : t' < n) (e : f t = f t') : t = t' := by
  rcases Nat.lt_trichotomy t t' with k | k | k
  · exact absurd e (h.mono _ _ k b).ne
  · exact k
  · exact absurd e.symm (h.mono _ _ k a).ne

/-- the side t is a side between consecutive integers -/
def Cl (n : ℕ) (f : ℕ → ℝ) (t : ℕ) : Prop := t + 1 < n ∧ f (t + 1) = f t + 1

open Classical in
/-- few sides are not between consecutive integers -/
theorem ncl (h : Colu n L X f) : ((Finset.range n).filter fun t => ¬ Cl n f t).card ≤ 2 * X.card + 1 := by
  have s : ((Finset.range n).filter fun t => ¬ Cl n f t) ⊆ ({n - 1} : Finset ℕ) ∪ (((Finset.range n).filter fun t => f t ∈ X) ∪ ((Finset.range n).filter fun t => t + 1 < n ∧ f (t + 1) ∈ X)) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_singleton] at ht ⊢
    obtain ⟨a, b⟩ := ht
    by_cases e : t + 1 < n
    · right
      by_contra q
      push Not at q
      exact b ⟨e, h.clean t e (fun k => (q.1 a) k) (fun k => (q.2 a e) k)⟩
    · left; omega
  have c1 : ((Finset.range n).filter fun t => f t ∈ X).card ≤ X.card :=
    Finset.card_le_card_of_injOn f (fun t ht => (Finset.mem_filter.1 ht).2) (fun a ha b hb e =>
      h.inj (Finset.mem_range.1 (Finset.mem_filter.1 ha).1) (Finset.mem_range.1 (Finset.mem_filter.1 hb).1) e)
  have c2 : ((Finset.range n).filter fun t => t + 1 < n ∧ f (t + 1) ∈ X).card ≤ X.card :=
    Finset.card_le_card_of_injOn (fun t => f (t + 1)) (fun t ht => (Finset.mem_filter.1 ht).2.2) (fun a ha b hb e => by
      have := h.inj (Finset.mem_filter.1 ha).2.1 (Finset.mem_filter.1 hb).2.1 e
      omega)
  have c3 := Finset.card_le_card s
  have c4 := Finset.card_union_le ({n - 1} : Finset ℕ) (((Finset.range n).filter fun t => f t ∈ X) ∪ ((Finset.range n).filter fun t => t + 1 < n ∧ f (t + 1) ∈ X))
  have c5 := Finset.card_union_le ((Finset.range n).filter fun t => f t ∈ X) ((Finset.range n).filter fun t => t + 1 < n ∧ f (t + 1) ∈ X)
  rw [Finset.card_singleton] at c4
  omega

/-- a polynomial of degree 4 with 5 roots is 0 -/
theorem quart {a0 a1 a2 a3 a4 : ℝ} (s : Finset ℝ) (hs : 5 ≤ s.card) (h : ∀ x ∈ s, a4 * x ^ 4 + a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0 = 0) :
    a4 = 0 ∧ a3 = 0 ∧ a2 = 0 ∧ a1 = 0 ∧ a0 = 0 := by
  open Polynomial in
  have z : (C a4 * X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0 : ℝ[X]) = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ s (fun x hx => ?_) ?_
    · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]; exact h x hx
    · refine lt_of_le_of_lt ?_ (by omega : 4 < s.card)
      compute_degree
  have c := fun k => congrArg (fun p : Polynomial ℝ => p.coeff k) z
  have c0 := c 0; have c1 := c 1; have c2 := c 2; have c3 := c 3; have c4 := c 4
  simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] at c0 c1 c2 c3 c4
  exact ⟨c4, c3, c2, c1, c0⟩

/-- THE PLANAR STEP -/
theorem plane (h : Colu n L X f) (h' : Colu n L X' f') (hL : 2 ≤ L) (hc : X.card = X'.card) (hs : ∀ x ∈ X, 2 * x < L) (hs' : ∀ x ∈ X', 2 * x < L)
    (big : 2 * X.card + 2 * X'.card + 7 ≤ n) (τ : ℕ → ℕ) (hτ : ∀ t, t < n → τ t < n) (inj : ∀ t t', t < n → t' < n → τ t = τ t' → t = t')
    {A0 A1 A2 B0 B1 B2 : ℝ} (nz : ¬ (A1 = 0 ∧ B1 = 0))
    (H : ∀ t, t < n → pp n f' (τ t) = A0 + A1 * pp n f t + A2 * qq n f t ∧ qq n f' (τ t) = B0 + B1 * pp n f t + B2 * qq n f t) : X = X' := by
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
  apply Finset.eq_of_subset_of_card_le _ hc.ge
  intro x hx
  obtain ⟨t, t1, rfl, t2⟩ := loc x hx
  have u := h.mono t (t + 1) (by omega) t1
  have u' := h'.mono (τ t) (τ t + 1) (by omega) t2
  obtain ⟨k1, k2⟩ := H t (by omega)
  simp only [pp, qq, if_pos t1, if_pos t2] at k1 k2
  rcases B2s with rfl | rfl
  · have B0z : B0 = 0 := by linarith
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
  · exfalso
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
    have b := hs _ hx
    rcases h'.mem (τ t + 1) t2 with k | ⟨k, hk⟩
    · have := hs' _ k
      linarith
    · obtain ⟨l, hl⟩ := h.int
      refine h.nint _ hx ((l : ℤ) - k) ?_
      push_cast
      linarith

end

/-- the columns of the host -/
theorem colu {N1 : ℕ} {X : Finset ℝ} (hX : Good N1 X) : Colu (N1 + X.card + 100 + 1) ((N1 : ℝ) + 100) X (col N1 X) := by
  have mono : ∀ t t', t < t' → t' < N1 + X.card + 100 + 1 → col N1 X t < col N1 X t' := fun t t' a b => col_mono hX a b
  have last : col N1 X (N1 + X.card + 100 + 1 - 1) = (N1 : ℝ) + 100 := by
    have := col_big hX 100 le_rfl
    rw [show N1 + X.card + 100 + 1 - 1 = N1 + X.card + 100 by omega, this]; norm_num
  have zero : col N1 X 0 = 0 := by
    obtain ⟨t, a, b⟩ := col_surj hX (Or.inr ⟨0, by omega, rfl⟩ : (((0 : ℕ) : ℝ)) ∈ Cols (N1 + 100) X)
    rcases Nat.eq_zero_or_pos t with k | k
    · rw [k] at b; simpa using b
    · exfalso
      have c := col_mono hX k a
      rw [b] at c
      rcases col_mem hX (t := 0) (by simp only [nn]; omega) with m | ⟨m, -, hm⟩
      · have := (hX _ m).1; push_cast at c; linarith
      · rw [hm] at c; have : m < 0 := by exact_mod_cast c
        omega
  have mem : ∀ t, t < N1 + X.card + 100 + 1 → col N1 X t ∈ X ∨ ∃ k : ℕ, col N1 X t = k := fun t a => by
    rcases col_mem hX a with m | ⟨m, -, hm⟩
    · exact Or.inl m
    · exact Or.inr ⟨m, hm⟩
  have step : ∀ t, t + 1 < N1 + X.card + 100 + 1 → col N1 X (t + 1) ≤ col N1 X t + 1 := by
    intro t ht
    have p : 0 ≤ col N1 X t := by
      rcases Nat.eq_zero_or_pos t with k | k
      · rw [k, zero]
      · have := mono 0 t k (by omega); rw [zero] at this; exact this.le
    have q : col N1 X t < (N1 : ℝ) + 100 := by rw [← last]; exact mono _ _ (by omega) (by omega)
    have q1 : ⌊col N1 X t⌋₊ < N1 + 100 := by
      rw [Nat.floor_lt p]; push_cast; exact q
    obtain ⟨t', a, b⟩ := col_surj hX (Or.inr ⟨⌊col N1 X t⌋₊ + 1, by omega, rfl⟩ : (((⌊col N1 X t⌋₊ + 1 : ℕ) : ℝ)) ∈ Cols (N1 + 100) X)
    have c : t < t' := by
      rw [← col_lt_iff hX (by simp only [nn]; omega) a, b]
      push_cast; exact Nat.lt_floor_add_one _
    have d : col N1 X (t + 1) ≤ col N1 X t' := by
      rcases Nat.lt_or_eq_of_le (show t + 1 ≤ t' from c) with k | k
      · exact (mono _ _ k a).le
      · rw [k]
    rw [b] at d
    push_cast at d
    linarith [Nat.floor_le p]
  refine ⟨mono, zero, last, ⟨N1 + 100, by push_cast; ring⟩, step, ?_, mem, ?_, ?_, fun x hx k => (hX x hx).2.2 k⟩
  · intro t ht a b
    obtain ⟨k, hk⟩ := (mem t (by omega)).resolve_left a
    obtain ⟨m, hm⟩ := (mem (t + 1) ht).resolve_left b
    have c := mono t (t + 1) (by omega) ht
    have d := step t ht
    rw [hk, hm] at c d ⊢
    have c' : k < m := by exact_mod_cast c
    have d' : m ≤ k + 1 := by exact_mod_cast d
    have : m = k + 1 := by omega
    rw [this]; push_cast; ring
  · intro x hx
    exact col_surj hX (Or.inl hx)
  · intro x hx
    have := hX x hx
    exact ⟨this.1, by linarith [this.2.1]⟩

end PT4.Nls
