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
a linear map that permutes the vertex rays carries the column vertices to column vertices (step (A)); two abstract counting lemmas.
(1) Three different sides of a polygon are linearly independent vectors of R^3 (`indep3`): the form "value at the two ends of the side t" is 0 on the side t and positive on each other side; in a relation a1 v1 + a2 v2 + a3 v3 = 0 each two of the three numbers have opposite signs or are 0, so all are 0. So a linear form on R^3 that is not 0 is 0 on at most two sides (`two`).
(2) `toCols`: let P, Q be the last two coordinates of the image of the space W1 of the column sides. If some column goes to a vertex y0 that is not a column, Q is not 0. For each y that is not a column let F_y = v(y) P - u(y) Q; it is 0 at each column whose image is a column or has the same direction u : v as y. If some F_y = 0, all columns with an image outside the columns have images in one direction, at most two columns have Q = 0, and the images are counted by `half`: n <= 2 + R + n/2 + 1. If no F_y is 0, each direction has at most two columns, and there are at most R + 400 directions: n <= 2 (1 + R + 400). Both are false for large n.

=== STATEMENTS
* Ev, indep3, two, toCols, tang : Their vertices are vectors of R^5: column sides (sides of a polygon with the vertices (x, x^2), x in a list of columns: the integers 0, .., L = N1 + 100 and a finite set X of non-integers), row sides (the same for the integers 0, .., M1 + 100), caps C0 (functions la (x-c)^2 + mu (z-d)^2 - rho from a list `cap0` with names d in `Ix0`) and finitely many caps of a system. A cap is a column cap if it is cdom t s, cD i or cX i.
-/

/-! # Classes: nl span

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Arith

namespace PT4.Nls

section

variable {n : ℕ} {L : ℝ} {X : Finset ℝ} {f : ℕ → ℝ}

/-- the sum of the values at the two ends of the side t -/
noncomputable def Ev (n : ℕ) (f : ℕ → ℝ) (t : ℕ) (w : Fin 3 → ℝ) : ℝ :=
  if t + 1 < n then 2 * w 0 + (f t + f (t + 1)) * w 1 + (f t ^ 2 + f (t + 1) ^ 2) * w 2 else 2 * w 0 + (f t + f 0) * w 1 + (f t ^ 2 + f 0 ^ 2) * w 2

theorem Ev_self (t : ℕ) : Ev n f t (side n f t) = 0 := by
  unfold Ev side
  split_ifs <;> simp <;> ring

theorem Ev_pos (h : Colu n L X f) (hn : 3 ≤ n) {t t' : ℕ} (a : t < n) (b : t' < n) (e : t ≠ t') : 0 < Ev n f t (side n f t') := by
  have le : ∀ i j, i ≤ j → j < n → f i ≤ f j := fun i j k l => by
    rcases Nat.lt_or_eq_of_le k with q | q
    · exact (h.mono i j q l).le
    · rw [q]
  unfold Ev side
  by_cases c : t + 1 < n <;> by_cases c' : t' + 1 < n
  · rw [ite_eq_left c, ite_eq_left c']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rcases Nat.lt_or_gt_of_ne e with q | q
    · have x1 := h.mono t t' q b
      have x2 := h.mono t' (t' + 1) (by omega) c'
      have x3 := le (t + 1) t' q b
      nlinarith [mul_pos (sub_pos.2 x1) (sub_pos.2 (x1.trans x2)), mul_nonneg (sub_nonneg.2 x3) (sub_nonneg.2 (x3.trans x2.le))]
    · have x1 := h.mono (t') (t' + 1) (by omega) c'
      have x3 := le (t' + 1) t q a
      have x2 := h.mono t (t + 1) (by omega) c
      nlinarith [mul_nonneg (sub_nonneg.2 (x1.le.trans x3)) (sub_nonneg.2 x3), mul_pos (sub_pos.2 (lt_of_lt_of_le x1 (x3.trans x2.le))) (sub_pos.2 (lt_of_le_of_lt x3 x2))]
  · have q : t' = n - 1 := by omega
    rw [ite_eq_left c, ite_eq_right c']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have z := h.zero
    have x0 := le 0 t (by omega) a
    have x1 := h.mono t (t + 1) (by omega) c
    have x2 := le (t + 1) t' (by omega) b
    rw [z] at x0 ⊢
    have g1 : 0 ≤ f t * (f t' - f t) := mul_nonneg x0 (by linarith)
    have g2 : 0 ≤ f (t + 1) * (f t' - f (t + 1)) := mul_nonneg (by linarith) (by linarith)
    rcases Nat.eq_zero_or_pos t with k | k
    · have x3 := h.mono (t + 1) t' (by omega) b
      have g3 : 0 < f (t + 1) * (f t' - f (t + 1)) := mul_pos (by linarith) (by linarith)
      nlinarith
    · have x3 := h.mono 0 t k a
      rw [z] at x3
      have g3 : 0 < f t * (f t' - f t) := mul_pos x3 (by linarith)
      nlinarith
  · have q : t = n - 1 := by omega
    rw [ite_eq_right c, ite_eq_left c']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have z := h.zero
    have x0 := le 0 t' (by omega) b
    have x1 := h.mono t' (t' + 1) (by omega) c'
    have x2 := le (t' + 1) t (by omega) a
    rw [z] at x0 ⊢
    have g1 : 0 ≤ f t' * f (t' + 1) := mul_nonneg x0 (by linarith)
    have g2 : 0 ≤ (f t - f t') * (f t - f (t' + 1)) := mul_nonneg (by linarith) (by linarith)
    rcases Nat.eq_zero_or_pos t' with k | k
    · have x3 := h.mono (t' + 1) t (by omega) a
      have g3 : 0 < (f t - f t') * (f t - f (t' + 1)) := mul_pos (by linarith) (by linarith)
      nlinarith
    · have x3 := h.mono 0 t' k b
      rw [z] at x3
      have g3 : 0 < f t' * f (t' + 1) := mul_pos x3 (by linarith)
      nlinarith
  · omega

theorem Ev_lin (t : ℕ) (a1 a2 a3 : ℝ) (u v w : Fin 3 → ℝ) : Ev n f t (a1 • u + a2 • v + a3 • w) = a1 * Ev n f t u + a2 * Ev n f t v + a3 * Ev n f t w := by
  unfold Ev
  split_ifs <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- three different sides are linearly independent -/
theorem indep3 (h : Colu n L X f) {t1 t2 t3 : ℕ} (l1 : t1 < n) (l2 : t2 < n) (l3 : t3 < n) (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3) :
    LinearIndependent ℝ ![side n f t1, side n f t2, side n f t3] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
  have z : ∀ t, Ev n f t (0 : Fin 3 → ℝ) = 0 := fun t => by unfold Ev; split_ifs <;> simp
  have r1 := Ev_lin (n := n) (f := f) t1 (g 0) (g 1) (g 2) (side n f t1) (side n f t2) (side n f t3)
  have r2 := Ev_lin (n := n) (f := f) t2 (g 0) (g 1) (g 2) (side n f t1) (side n f t2) (side n f t3)
  have r3 := Ev_lin (n := n) (f := f) t3 (g 0) (g 1) (g 2) (side n f t1) (side n f t2) (side n f t3)
  rw [hg, z, Ev_self] at r1 r2 r3
  have p12 := Ev_pos h (by omega) l1 l2 h12; have p13 := Ev_pos h (by omega) l1 l3 h13; have p23 := Ev_pos h (by omega) l2 l3 h23
  have p21 := Ev_pos h (by omega) l2 l1 h12.symm; have p31 := Ev_pos h (by omega) l3 l1 h13.symm; have p32 := Ev_pos h (by omega) l3 l2 h23.symm
  -- two numbers with p x + q y = 0, p, q > 0
  have two : ∀ p q x y : ℝ, 0 < p → 0 < q → x * p + y * q = 0 → (0 < x → y < 0) ∧ (x < 0 → 0 < y) ∧ (x = 0 → y = 0) := by
    intro p q x y hp hq e
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
    · by_contra c; have := mul_pos k hp; have := mul_nonneg (not_lt.1 c) hq.le; linarith
    · by_contra c; have := mul_neg_of_neg_of_pos k hp; have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 c) hq.le; linarith
    · subst k; simpa [hq.ne'] using e
  have a := two _ _ (g 1) (g 2) p12 p13 (by linarith)
  have b := two _ _ (g 0) (g 2) p21 p23 (by linarith)
  have c := two _ _ (g 0) (g 1) p31 p32 (by linarith)
  have g0 : g 0 = 0 := by
    rcases lt_trichotomy (g 0) 0 with k | k | k
    · have := b.2.1 k; have k2 := c.2.1 k; have := a.1 k2; linarith
    · exact k
    · have := b.1 k; have k2 := c.1 k; have := a.2.1 k2; linarith
  intro i
  fin_cases i
  · exact g0
  · exact c.2.2 g0
  · exact b.2.2 g0

/-- a form that is not 0 is 0 on at most two sides -/
theorem two (h : Colu n L X f) [NeZero n] (ψ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (hψ : ψ ≠ 0) (S : Finset (ZMod n)) (hS : ∀ t ∈ S, ψ (side n f t.val) = 0) : S.card ≤ 2 := by
  by_contra c
  obtain ⟨a, ha, b, hb, d, hd, e1, e2, e3⟩ := Finset.two_lt_card.1 (not_le.1 c)
  have v : ∀ x y : ZMod n, x ≠ y → x.val ≠ y.val := fun x y k q => k (ZMod.val_injective n q)
  have li := indep3 h (ZMod.val_lt a) (ZMod.val_lt b) (ZMod.val_lt d) (v _ _ e1) (v _ _ e2) (v _ _ e3)
  have sp := li.span_eq_top_of_card_eq_finrank' (by simp)
  refine hψ (LinearMap.ext_on sp ?_)
  rintro x ⟨i, rfl⟩
  fin_cases i
  · exact hS a ha
  · exact hS b hb
  · exact hS d hd

end

/-- STEP (A), abstract form -/
theorem toCols {Y R : Type} [Fintype R] {n : ℕ} [NeZero n] (s : ZMod n → Fin 3 → ℝ)
    (two : ∀ ψ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, ψ ≠ 0 → ∀ S : Finset (ZMod n), (∀ t ∈ S, ψ (s t) = 0) → S.card ≤ 2)
    (P Q : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (τ : ZMod n → ZMod n ⊕ Y) (inj : Function.Injective τ) (l : ZMod n → ℝ) (hl : ∀ t, l t ≠ 0) (u v : Y → ℝ) (hv : ∀ y, v y ≠ 0)
    (h0 : ∀ t t', τ t = .inl t' → P (s t) = 0 ∧ Q (s t) = 0) (h1 : ∀ t y, τ t = .inr y → P (s t) = l t * u y ∧ Q (s t) = l t * v y)
    (key : Y → R ⊕ Fin 400) (hkey : ∀ y y', key y = key y' → u y * v y' = u y' * v y)
    (half : Y → R ⊕ ℕ) (hb : ∀ y i, half y = .inr i → i < n / 2 + 1) (hh : ∀ y y', u y * v y' = u y' * v y → half y = half y' → y = y')
    (big : 2 * Fintype.card R + 1000 < n) (t : ZMod n) : ∃ t', τ t = .inl t' := by
  classical
  rcases e0 : τ t with t' | y0
  · exact ⟨t', rfl⟩
  exfalso
  let F : Y → (Fin 3 → ℝ) →ₗ[ℝ] ℝ := fun y => v y • P - u y • Q
  have Fa : ∀ y w, F y w = v y * P w - u y * Q w := fun y w => rfl
  have F0 : ∀ y t t', τ t = .inl t' → F y (s t) = 0 := fun y t t' k => by rw [Fa, (h0 t t' k).1, (h0 t t' k).2]; ring
  have F1 : ∀ y t y', τ t = .inr y' → u y * v y' = u y' * v y → F y (s t) = 0 := fun y t y' k q => by
    rw [Fa, (h1 t y' k).1, (h1 t y' k).2]; linear_combination -l t * q
  by_cases C : ∃ y, F y = 0
  · obtain ⟨y, hy⟩ := C
    have Qn : Q ≠ 0 := fun k => by
      have := (h1 t y0 e0).2
      rw [k] at this
      exact mul_ne_zero (hl t) (hv y0) this.symm
    have par : ∀ t y', τ t = .inr y' → u y' * v y = u y * v y' := fun t y' k => by
      have a := Fa y (s t)
      rw [hy, (h1 t y' k).1, (h1 t y' k).2] at a
      have b : l t * (u y' * v y - u y * v y') = 0 := by
        have : (0 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (s t) = 0 := rfl
        rw [this] at a; linear_combination -a
      exact sub_eq_zero.1 ((mul_eq_zero.1 b).resolve_left (hl t))
    have par' : ∀ t y1 t' y2, τ t = .inr y1 → τ t' = .inr y2 → u y1 * v y2 = u y2 * v y1 := fun t y1 t' y2 k k' => by
      have a := par t y1 k
      have b := par t' y2 k'
      apply mul_left_cancel₀ (hv y)
      linear_combination v y2 * a - v y1 * b
    have c1 := two Q Qn (Finset.univ.filter fun t => Q (s t) = 0) (fun t k => (Finset.mem_filter.1 k).2)
    have c2 : (Finset.univ.filter fun t => ¬ Q (s t) = 0).card ≤ Fintype.card (R ⊕ Fin (n / 2 + 1)) := by
      let g : ZMod n → R ⊕ Fin (n / 2 + 1) := fun t => match τ t with
        | .inl _ => .inr 0
        | .inr y => match half y with
          | .inl r => .inl r
          | .inr i => .inr ⟨min i (n / 2), by omega⟩
      refine Finset.card_le_card_of_injOn (t := Finset.univ) g (fun _ _ => Finset.mem_univ _) ?_
      intro a ha b hb' e
      have na := (Finset.mem_filter.1 ha).2
      have nb := (Finset.mem_filter.1 hb').2
      rcases ea : τ a with a' | y1
      · exact absurd (h0 a a' ea).2 na
      rcases eb : τ b with b' | y2
      · exact absurd (h0 b b' eb).2 nb
      have hy12 : half y1 = half y2 := by
        simp only [g, ea, eb] at e
        rcases k1 : half y1 with r1 | i1 <;> rcases k2 : half y2 with r2 | i2 <;> simp only [k1, k2, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Fin.mk.injEq] at e
        · rw [e]
        · have := hb y1 i1 k1; have := hb y2 i2 k2
          congr 1; omega
      have := hh y1 y2 (par' a y1 b y2 ea eb) hy12
      exact inj (by rw [ea, eb, this])
    have c3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod n))) (fun t => Q (s t) = 0)
    rw [Finset.card_univ, ZMod.card] at c3
    rw [Fintype.card_sum, Fintype.card_fin] at c2
    omega
  · push Not at C
    let g : ZMod n → Option (R ⊕ Fin 400) := fun t => match τ t with
      | .inl _ => none
      | .inr y => some (key y)
    have c := Finset.card_le_mul_card_image (f := g) (Finset.univ : Finset (ZMod n)) 2 (by
      intro b hb'
      obtain ⟨t1, -, h2⟩ := Finset.mem_image.1 hb'
      rcases e1 : τ t1 with t' | y1
      · refine two (F y0) (C y0) _ (fun t2 k => ?_)
        have k := (Finset.mem_filter.1 k).2
        rcases e2 : τ t2 with t'' | y2
        · exact F0 y0 t2 t'' e2
        · rw [← h2] at k; simp only [g, e1, e2, reduceCtorEq] at k
      · refine two (F y1) (C y1) _ (fun t2 k => ?_)
        have k := (Finset.mem_filter.1 k).2
        rcases e2 : τ t2 with t'' | y2
        · exact F0 y1 t2 t'' e2
        · rw [← h2] at k; simp only [g, e1, e2, Option.some.injEq] at k
          exact F1 y1 t2 y2 e2 (hkey y1 y2 k.symm))
    have c' := Finset.card_le_univ (Finset.univ.image g)
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin] at c'
    rw [Finset.card_univ, ZMod.card] at c
    omega

/-- three numbers j with equal values of a form on the cap vectors force the form to be 0 on the lines at infinity -/
theorem tang {a b : ℝ} {g : ℕ → ℝ} {x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (h : ∀ i j : ℕ, g i - g j = ((3 * i + 1 / 2) ^ 2 - (3 * j + 1 / 2) ^ 2) / 2 * a - ((3 * i + 1 / 2) - (3 * j + 1 / 2)) * b)
    (e1 : g x = g y) (e2 : g x = g z) : a = 0 ∧ b = 0 := by
  have k1 := h x y; have k2 := h x z
  have c : ∀ i j : ℕ, i ≠ j → ((i : ℝ) - j) ≠ 0 := fun i j q r => q (by exact_mod_cast sub_eq_zero.1 r)
  have m1 : (3 * (x + y) + 1) / 2 * a - b = 0 := by
    apply mul_left_cancel₀ (c x y hxy); linear_combination (1 / 3) * (e1 - k1)
  have m2 : (3 * (x + z) + 1) / 2 * a - b = 0 := by
    apply mul_left_cancel₀ (c x z hxz); linear_combination (1 / 3) * (e2 - k2)
  have a0 : a = 0 := by
    apply mul_left_cancel₀ (c y z hyz); linear_combination (2 / 3) * (m1 - m2)
  exact ⟨a0, by rw [a0] at m1; linarith⟩

end PT4.Nls
