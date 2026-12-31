/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetAllDim.Steep

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The layers of small caps (D8, D10, D11): `layers`.

1. The elements of LA have positive coefficients at X and Z, so there is La1 with LA > 0 at all fibre points at corners with |x| >= La1 or |z| >= La1 (`far_pos`). Let Q bound the coordinates of the pins.
2. Take r + 2 different directions (c_i,t_i) (`dirs`), slopes be_0 = be_1 = 0, be_(j+2) = e_j, and one natural number rho so large that `arc` applies with La = La1 + 2 Q. For each pin a, each corner S and each i this gives five points (xi,ze) at which the cap i of the pin a is 0 and its other caps are positive. In these coordinates xi = ka (thin coordinate - that of the pin), ze = long coordinate - that of the pin, the caps of a do not depend on ka.
3. By `big` all large ka satisfy finitely many conditions: the caps of the pin a are positive at the inner points, at the other pins and at the cells of the other pins. [Same type: the thin coordinates of the pins differ. Different type: the long coordinate at the cell of a' is more than La >= 2 Q away from that of a', so it is different from the thin coordinate of a.] At the cells LA > 0 by the choice of La.
4. The numbers m of the linking caps are integers, 5 apart, and so large that LA and all steep caps are positive at x >= m - 2 and that all chosen points have x <= m - 3.
5. Each steep cap is known from its five cells at the level 0 and one at each e_j (`rim_rank`); each linking cap from its four points at each corner (`four`).

Words: KK_r = {X >= x^2, Z >= z^2} x [0,1]^r; a cell at a corner S is the fibre point (x,x^2,z,z^2;1_S).

1. RIM RANK. f has positive coefficients at X and Z and is 0 at five different cells at the level 0; at the level e_j one cell with f + b_j = 0 is given. Then a w in FF_r that is 0 at these 5 + r cells is a multiple of (f,b). Subtract from the FF-part of w the multiple of f that removes z^2. What is left, h0 + h1 x + h2 x^2 + h3 z, is 0 at the five cells. h3 = 0: at most two x, for each at most two z, so at most four cells, or h = 0. h3 /= 0: z is a quadratic function of x, the five x are different roots of a polynomial of degree 4; its coefficients at x^4 and x^2 give h2 = 0 and f2 h3^2 + f4 h1^2 = 0, which is false.
2. THE STEEP CAPS. Pin y = (x0,x0^2,z0,Z0;s0), Z0 > z0^2, s0 in (0,1)^r (type 1; for type 2 exchange the factors). Take r + 2 different unit vectors (c_i,t_i) with positive algebraic coordinates, the slopes be_0 = be_1 = 0, be_(j+1) = e_j (j = 1..r), and natural numbers rho, ka: Y_i = ka^2 (X - 2 x0 x + x0^2) - 2 rho c_i ka (x-x0) + Z - Z0 - 2 z0 (z-z0) - 2 rho t_i (z-z0) + be_i.(s-s0). Value at any point: ka^2 (X-x^2) + (ka(x-x0) - rho c_i)^2 + (Z-z^2) + (z-z0-rho t_i)^2 - (rho^2 + Z0 - z0^2 - be_i.(s-s0)). So Y_i(y) = 0. The difference from (5.1) is the term with c_i. It is allowed, because v, v' (the functions of (x,X) that are 0 at (x0,x0^2)) contain it.
3. RANK AT THE PIN (`pin_det`). Let a form be 0 at v, v' and all Y_i; subtract a multiple of T(y), so that it is 0 at 1, x, X. With A, B, h_j its values at Z, z, s_j: A - B (2 z0 + 2 rho t_i) + be_i.h = 0. i = 0, 1: B = 0, A = 0, since t_0 /= t_1. The others: h_j = 0.
4. FREE ARCS. Put xi = ka (x-x0), ze = z-z0. At the cells of one corner Y_l is |P|^2 - 2 rho n_l.P - de + u_l, P = (xi,ze), n_l = (c_l,t_l), de = Z0 - z0^2 > 0, |u_l| <= 1; ka does not occur. The zeros of Y_i are the circle with the centre rho n_i and R^2 = rho^2 + de - u_i. At P* = (rho+R) n_i, for l /= i: Y_l(P*) = Y_l(P*) - Y_i(P*) = 2 rho (rho+R)(1 - n_i.n_l) + u_l - u_i > 0 if rho^2 (1 - n_i.n_l) > 1. So an arc about P* is outside all other circles, at EACH corner. Both coordinates of P* are > rho min(c_i,t_i), so as large as one likes. Near P* the circle is a graph over each axis. So there are five cells on the arc with rational z and algebraic x: for type 1 take ze + z0 rational and solve for xi; for type 2 take the thin coordinate xi rational (z = z0 + xi/ka, z0 rational) and solve for the other one.
5. ORDER OF THE CHOICES. First La: LA > 0 at all cells with |x| >= La or |z| >= La, and Q >= all |coordinates| of pins. Then rho (gap; long coordinate on the arcs > La + 2Q). Then the arcs and cells in the coordinates (xi,ze). Then ka, one number for all pins, so large that finitely many conditions hold: the caps of y are > 0 at each inner point, at each other pin, at the cells of each other pin. [Value >= ka^2 e + (ka De + const)^2 - const with e = X - x^2 >= 0, and e > 0 or De /= 0: same type: the x0 are different; other type: the long coordinate at the cells is > La + 2Q away from the pin, so De > 0.] LA > 0 at the cells by La.
6. LINKING CAPS ((5.8)). (x-m)^2 + z^2 - 4 + 3 s_j, two integers m for each j, 5 apart, all large. The four points at distance 2 (s_j = 0) and 1 (s_j = 1) in the directions of the axes suffice (`four`): integer cells. In the host b + N x, k + N z this gives (C2).

Notes on the statements. The conclusion is `Layers`. Pins with algebraic coordinates; for type 2 with a rational z; pins of one type have different x (type 1) or z (type 2). Any finite number of pins, caps and inner points, also none; any r >= 0 (for r = 0 there are no linking caps). LA needs only positive coefficients at X and Z; that c in LA is 0 at its pin is not used here.

=== STATEMENTS
* layers : Words (the polar side). r = d - 4 >= 0. FF = R^5 = the affine functions e0 + e1 x + e2 X + e3 z + e4 Z; FF r = FF x R^r, the last r numbers are the coefficients of s_1, .., s_r. The form ev y on FF r is the value at the point y = (x,X,z,Z;s). KK_r is the set X >= x^2, Z >= z^2, 0 <= s_j <= 1. A cell (x,z) at the corner S is the point (x,x^2,z,z^2;1_S). A cap is an element of FF r. A base (`Base`) is a system of two polygons (side functions v_i, u_i), finitely many caps of FF, and a form B.A t c for each cell (t,c); some cells are in OK.
* far_pos : Caps with positive coefficients at X and Z are positive far away
* steep_cl : The caps of a pin at its own cells do not depend on ka
* arcB : The arcs for both types: rational rows, algebraic columns
* steep_large : a cap of a pin is positive at a point of KK_r that is not on its thin line, for all large ka
* steep_cells : The same at the cells of another pin
-/

/-! # Facet all dim: lay

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Dim.Lay

open PT4.Dim.Flo (Pt ev ev_apply Inner Pin tag AlgPt)

variable {r : ℕ}

theorem fib_tag (b : Bool) (x z : ℝ) (S : Finset (Fin r)) : tag b (fib x z S) = if b then x else z := by cases b <;> simp [tag, fib]

theorem fib_TH (b : Bool) (x z : ℝ) (S : Finset (Fin r)) : TH b (fib x z S) = tag b (fib x z S) ^ 2 := by cases b <;> simp [tag, fib, TH]

theorem highquad {p : ℝ} (hp : 0 < p) (q C : ℝ) : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ x, Q ≤ |x| → C < p * x ^ 2 + q * x := by
  refine ⟨(|q| + |C| + 1) / p + 1, by positivity, fun x hx => ?_⟩
  have h1 : 1 ≤ |x| := le_trans (by have : 0 ≤ (|q| + |C| + 1) / p := by positivity
                                    linarith) hx
  have h2 : |q| + |C| + 1 ≤ p * |x| := by
    have : (|q| + |C| + 1) / p ≤ |x| := by linarith
    rw [div_le_iff₀ hp] at this; linarith
  have h3 : -(|q| * |x|) ≤ q * x := by rw [← abs_mul]; exact neg_abs_le _
  have h4 : (|q| + |C| + 1) * |x| ≤ p * |x| * |x| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have h5 : |x| * |x| = x ^ 2 := by rw [abs_mul_abs_self, pow_two]
  have h6 := le_abs_self C
  have h7 : |C| ≤ |C| * |x| := le_mul_of_one_le_right (abs_nonneg _) h1
  rw [mul_assoc, h5] at h4
  nlinarith

theorem lowquad {p : ℝ} (hp : 0 < p) (q x : ℝ) : -(q ^ 2 / (4 * p)) ≤ p * x ^ 2 + q * x := by
  have : p * x ^ 2 + q * x + q ^ 2 / (4 * p) = (2 * p * x + q) ^ 2 / (4 * p) := by field_simp; ring
  have h : 0 ≤ (2 * p * x + q) ^ 2 / (4 * p) := by positivity
  linarith

/-- caps with positive coefficients at X and Z are positive far away -/
theorem far_pos {K : Type} [Finite K] (D : K → FF r) (hD : ∀ i, 0 < (D i).1 2 ∧ 0 < (D i).1 4) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ i x z S, (Q ≤ |x| ∨ Q ≤ |z|) → 0 < ev (fib x z S) (D i) := by
  have one : ∀ i, ∃ Q : ℝ, 0 ≤ Q ∧ ∀ x z S, (Q ≤ |x| ∨ Q ≤ |z|) → 0 < ev (fib x z S) (D i) := by
    intro i
    obtain ⟨p1, p2⟩ := hD i
    obtain ⟨A, hA⟩ : ∃ A, A = |(D i).1 0| + ∑ j, |(D i).2 j| := ⟨_, rfl⟩
    obtain ⟨Q1, q1, h1⟩ := highquad p1 ((D i).1 1) (A + (D i).1 3 ^ 2 / (4 * (D i).1 4))
    obtain ⟨Q2, q2, h2⟩ := highquad p2 ((D i).1 3) (A + (D i).1 1 ^ 2 / (4 * (D i).1 2))
    refine ⟨max Q1 Q2, q1.trans (le_max_left _ _), fun x z S h => ?_⟩
    rw [ev_fib, TL_apply, cellF_apply]
    have hs : -∑ j, |(D i).2 j| ≤ ∑ j ∈ S, (D i).2 j := by
      have a1 := Finset.abs_sum_le_sum_abs (fun j => (D i).2 j) S
      have a2 : ∑ j ∈ S, |(D i).2 j| ≤ ∑ j, |(D i).2 j| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
      have := neg_abs_le (∑ j ∈ S, (D i).2 j)
      linarith
    have h0 := neg_abs_le ((D i).1 0)
    rcases h with h | h
    · have := h1 x ((le_max_left _ _).trans h)
      have := lowquad p2 ((D i).1 3) z
      nlinarith
    · have := h2 z ((le_max_right _ _).trans h)
      have := lowquad p1 ((D i).1 1) x
      nlinarith
  choose Q q0 hQ using one
  obtain ⟨u, hu⟩ := (Set.finite_range Q).bddAbove
  refine ⟨max u 0, le_max_right _ _, fun i x z S h => hQ i x z S ?_⟩
  have := (hu ⟨i, rfl⟩).trans (le_max_left u 0)
  exact h.imp this.trans this.trans

theorem lnk_val (m : ℝ) (j : Fin r) (p : Pt r) :
    ev p (lnk m j) = (p.1 0 - m) ^ 2 + (p.1 1 - p.1 0 ^ 2) + (p.1 3 - p.1 2 ^ 2) + p.1 2 ^ 2 - 4 + 3 * p.2 j := by
  rw [ev_apply]
  have : ∑ i, p.2 i * (lnk m j).2 i = 3 * p.2 j := by
    rw [Finset.sum_eq_single j]
    · simp [lnk]; ring
    · intro i _ h; simp [lnk, h]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [this]; simp [lnk]; ring

theorem lnk_pos {m : ℝ} {j : Fin r} {p : Pt r} (h0 : p.1 0 ^ 2 ≤ p.1 1) (h1 : p.1 2 ^ 2 ≤ p.1 3) (h2 : 0 ≤ p.2 j) (h3 : 2 < |p.1 0 - m|) : 0 < ev p (lnk m j) := by
  rw [lnk_val]
  have : (2 : ℝ) ^ 2 < (p.1 0 - m) ^ 2 := by rw [← sq_abs (p.1 0 - m)]; gcongr
  nlinarith [sq_nonneg (p.1 2)]

/-- the point with the scaled coordinates (xi,ze) at the pin y of type b, as a cell -/
noncomputable def cl (b : Bool) (y : Pt r) (ka : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if b then (tag b y + p.1 / ka, tag (!b) y + p.2) else (tag (!b) y + p.2, tag b y + p.1 / ka)

theorem cl_tag (b : Bool) (y : Pt r) (ka : ℝ) (p : ℝ × ℝ) (S : Finset (Fin r)) : tag b (fib (cl b y ka p).1 (cl b y ka p).2 S) = tag b y + p.1 / ka := by
  cases b <;> simp [fib_tag, cl]

theorem cl_tag' (b : Bool) (y : Pt r) (ka : ℝ) (p : ℝ × ℝ) (S : Finset (Fin r)) : tag (!b) (fib (cl b y ka p).1 (cl b y ka p).2 S) = tag (!b) y + p.2 := by
  cases b <;> simp [fib_tag, cl]

theorem cl_inj {b : Bool} {y : Pt r} {ka : ℝ} (hk : ka ≠ 0) : Function.Injective (cl b y ka) := fun p q h => by
  cases b <;> simp only [cl, Bool.false_eq_true, ite_true, ite_false, Prod.mk.injEq, add_right_inj, div_left_inj' hk] at h
  · exact Prod.ext h.2 h.1
  · exact Prod.ext h.1 h.2

/-- the sum over the levels at a corner -/
def lev (S : Finset (Fin r)) (y : Pt r) (i : Fin (r + 2)) : ℝ := ∑ j, slp r i j * ((if j ∈ S then 1 else 0) - y.2 j)

theorem lev_le {b : Bool} {y : Pt r} (hy : Pin b y) (S : Finset (Fin r)) (i : Fin (r + 2)) : |lev S y i| ≤ 1 := by
  unfold lev
  rcases slp_sum i (fun j => (if j ∈ S then (1 : ℝ) else 0) - y.2 j) with h | ⟨j, h⟩
  · rw [h]; simp
  · rw [h]
    obtain ⟨h1, h2⟩ := hy.2.2 j
    rw [abs_le]
    split_ifs <;> constructor <;> linarith

/-- the caps of a pin at its own cells do not depend on ka -/
theorem steep_cl (b : Bool) (y : Pt r) {ka : ℝ} (hk : ka ≠ 0) (ρ c t : ℝ) (h : c ^ 2 + t ^ 2 = 1) (i : Fin (r + 2)) (p : ℝ × ℝ) (S : Finset (Fin r)) :
    ev (fib (cl b y ka p).1 (cl b y ka p).2 S) (steep b y ka ρ c t (slp r i)) = GG ρ (TH (!b) y - tag (!b) y ^ 2) c t (lev S y i) p := by
  rw [steep_val b y _ ka ρ c t h, fib_TH, fib_TH, cl_tag, cl_tag']
  have : ka * (tag b y + p.1 / ka - tag b y) = p.1 := by field_simp; ring
  rw [this]
  have e : ∑ j, slp r i j * ((fib (cl b y ka p).1 (cl b y ka p).2 S).2 j - y.2 j) = lev S y i := rfl
  rw [e]
  simp only [GG]; linear_combination ρ ^ 2 * h

/-- the arcs for both types: rational rows, algebraic columns -/
theorem arcB (b : Bool) (y : Pt r) (hy : Pin b y) (ha : AlgPt y) (hq : b = false → ∃ q : ℚ, y.1 2 = q) (c t : Fin (r + 2) → ℝ) (hc : ∀ i, 0 < c i) (ht : ∀ i, 0 < t i)
    (hn : ∀ i, c i ^ 2 + t i ^ 2 = 1) (halg : ∀ i, IsAlgebraic ℚ (c i) ∧ IsAlgebraic ℚ (t i)) {La : ℝ} {ρ : ℕ} (hρ : 1 ≤ ρ)
    (gap : ∀ i l, l ≠ i → 1 < (ρ : ℝ) ^ 2 * (1 - (c i * c l + t i * t l))) (far : ∀ i, La < ρ * c i ∧ La < ρ * t i) (S : Finset (Fin r)) (i : Fin (r + 2)) :
    ∃ p : Fin 5 → ℝ × ℝ, Function.Injective p ∧ ∀ k, GG ρ (TH (!b) y - tag (!b) y ^ 2) (c i) (t i) (lev S y i) (p k) = 0 ∧
      (∀ l, l ≠ i → 0 < GG ρ (TH (!b) y - tag (!b) y ^ 2) (c l) (t l) (lev S y l) (p k)) ∧ La < (p k).2 ∧
      ∀ ka : ℕ, IsAlgebraic ℚ (cl b y ka (p k)).1 ∧ ∃ q : ℚ, (cl b y ka (p k)).2 = q := by
  have r1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ar : IsAlgebraic ℚ (ρ : ℝ) := isAlgebraic_natCast ρ
  have al : IsAlgebraic ℚ (lev S y i) := by
    unfold lev
    rcases slp_sum i (fun j => (if j ∈ S then (1 : ℝ) else 0) - y.2 j) with h | ⟨j, h⟩
    · rw [h]; exact isAlgebraic_zero
    · rw [h]
      refine IsAlgebraic.sub ?_ (ha.2 j)
      split_ifs; exacts [isAlgebraic_one, isAlgebraic_zero]
  cases b
  · have hδ : 0 < TH true y - tag true y ^ 2 := sub_pos.2 (hy.2.1 rfl).2
    obtain ⟨p, h1, h2⟩ := arc t c (fun i => lev S y i) ht hc (fun i => by rw [add_comm]; exact hn i) (fun i => lev_le hy S i) r1 hδ
      (fun i l h => by rw [add_comm]; exact gap i l h) (fun i => (far i).symm) 0 i
    have sw : ∀ (l : Fin (r + 2)) (q : ℝ × ℝ), GG ρ (TH true y - tag true y ^ 2) (c l) (t l) (lev S y l) q.swap = GG ρ (TH true y - tag true y ^ 2) (t l) (c l) (lev S y l) q :=
      fun l q => by simp only [GG, Prod.fst_swap, Prod.snd_swap]; ring
    refine ⟨fun k => (p k).swap, fun a b h => h1 (Prod.swap_injective h), fun k => ?_⟩
    obtain ⟨q1, q2, q3, -, ⟨q, q5⟩, q6⟩ := h2 k
    refine ⟨by rw [Bool.not_false, sw]; exact q1, fun l hl => by rw [Bool.not_false, sw]; exact q2 l hl, q3, fun ka => ⟨?_, ?_⟩⟩
    · have := q6 ar ((ha.1 1).sub ((ha.1 0).pow 2)) (halg i).2 (halg i).1 al isAlgebraic_zero
      simpa [cl, tag] using (ha.1 0).add this
    · obtain ⟨q0, h0⟩ := hq rfl
      refine ⟨q0 + q / ka, ?_⟩
      rw [add_zero] at q5
      simp [cl, tag, h0, q5]
  · have hδ : 0 < TH false y - tag false y ^ 2 := sub_pos.2 (hy.1 rfl).2
    obtain ⟨p, h1, h2⟩ := arc c t (fun i => lev S y i) hc ht hn (fun i => lev_le hy S i) r1 hδ gap far (tag false y) i
    refine ⟨p, h1, fun k => ?_⟩
    obtain ⟨q1, q2, -, q3, ⟨q, q5⟩, q6⟩ := h2 k
    refine ⟨q1, q2, q3, fun ka => ⟨?_, q, ?_⟩⟩
    · have := q6 ar ((ha.1 3).sub ((ha.1 2).pow 2)) (halg i).1 (halg i).2 al (ha.1 2)
      simpa [cl, tag, div_eq_mul_inv] using (ha.1 0).add (this.mul (isAlgebraic_natCast ka).inv)
    · rw [← q5]; simp [cl, tag]; ring

/-- a cap of a pin is positive at a point of KK_r that is not on its thin line, for all large ka -/
theorem steep_large (b : Bool) (y p : Pt r) (ρ c t : ℝ) (h : c ^ 2 + t ^ 2 = 1) (be : Fin r → ℝ) (h1 : tag b p ^ 2 ≤ TH b p) (h2 : tag (!b) p ^ 2 ≤ TH (!b) p)
    (h3 : 0 < TH b p - tag b p ^ 2 ∨ tag b p - tag b y ≠ 0) : ∀ᶠ ka : ℕ in Filter.atTop, 0 < ev p (steep b y ka ρ c t be) := by
  refine (big (sub_nonneg.2 h1) h3 (ρ ^ 2 + (TH (!b) y - tag (!b) y ^ 2) - ∑ j, be j * (p.2 j - y.2 j)) (-(ρ * c))).mono fun ka hk => ?_
  rw [steep_val b y p ka ρ c t h]
  have := sq_nonneg (tag (!b) p - tag (!b) y - ρ * t)
  rw [← sub_eq_add_neg] at hk
  linarith

/-- the same at the cells of another pin -/
theorem steep_cells (b b' : Bool) (y y' : Pt r) (q : ℝ × ℝ) (S : Finset (Fin r)) (ρ c t : ℝ) (h : c ^ 2 + t ^ 2 = 1) (i : Fin (r + 2))
    (h1 : b = b' → tag b y ≠ tag b' y') (h2 : b ≠ b' → tag b' y + q.2 ≠ tag b' y') :
    ∀ᶠ ka : ℕ in Filter.atTop, 0 < ev (fib (cl b y ka q).1 (cl b y ka q).2 S) (steep b' y' ka ρ c t (slp r i)) := by
  by_cases hb : b = b'
  · subst hb
    filter_upwards [big le_rfl (Or.inr (sub_ne_zero.2 (h1 rfl))) (ρ ^ 2 + (TH (!b) y' - tag (!b) y' ^ 2) - lev S y' i) (q.1 - ρ * c), Filter.eventually_ge_atTop 1] with ka hk h0
    have k0 : (ka : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ ka := by exact_mod_cast h0
                                 positivity
    rw [steep_val b y' _ ka ρ c t h, fib_TH, fib_TH, cl_tag, cl_tag']
    have e : ∑ j, slp r i j * ((fib (cl b y ka q).1 (cl b y ka q).2 S).2 j - y'.2 j) = lev S y' i := rfl
    rw [e]
    have e2 : (ka : ℝ) * (tag b y + q.1 / ka - tag b y') - ρ * c = ka * (tag b y - tag b y') + (q.1 - ρ * c) := by field_simp; ring
    rw [e2]
    have := sq_nonneg (tag (!b) y + q.2 - tag (!b) y' - ρ * t)
    linarith
  · have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
    subst hb'
    filter_upwards [big le_rfl (Or.inr (sub_ne_zero.2 (h2 hb))) (ρ ^ 2 + (TH (!!b) y' - tag (!!b) y' ^ 2) - lev S y' i) (-(ρ * c))] with ka hk
    rw [steep_val (!b) y' _ ka ρ c t h, fib_TH, fib_TH, cl_tag', Bool.not_not, cl_tag]
    have e : ∑ j, slp r i j * ((fib (cl b y ka q).1 (cl b y ka q).2 S).2 j - y'.2 j) = lev S y' i := rfl
    rw [e]
    rw [Bool.not_not] at hk
    have := sq_nonneg (tag b y + q.1 / ka - tag b y' - ρ * t)
    rw [← sub_eq_add_neg] at hk
    linarith

theorem Pin.kk {b : Bool} {y : Pt r} (h : Pin b y) : y.1 0 ^ 2 ≤ y.1 1 ∧ y.1 2 ^ 2 ≤ y.1 3 := by
  cases b
  · exact ⟨(h.2.1 rfl).2.le, (h.2.1 rfl).1.ge⟩
  · exact ⟨(h.1 rfl).1.ge, (h.1 rfl).2.le⟩

theorem kk_tag {p : Pt r} (h : p.1 0 ^ 2 ≤ p.1 1 ∧ p.1 2 ^ 2 ≤ p.1 3) (b : Bool) : tag b p ^ 2 ≤ TH b p := by
  cases b
  · exact h.2
  · exact h.1

/-- D8, D10, D11: THE LAYERS OF SMALL CAPS -/
theorem layers {ι Pn Γ : Type} [Finite ι] [Finite Pn] [Finite Γ] (LA : ι → FF r) (hLA : ∀ i, 0 < (LA i).1 2 ∧ 0 < (LA i).1 4)
    (ty : Pn → Bool) (y : Pn → Pt r) (hy : ∀ a, Pin (ty a) (y a)) (halg : ∀ a, AlgPt (y a)) (hrat : ∀ a, ty a = false → ∃ q : ℚ, (y a).1 2 = q)
    (htag : ∀ a b, a ≠ b → ty a = ty b → tag (ty a) (y a) ≠ tag (ty b) (y b)) (g : Γ → Pt r) (hg : ∀ c, Inner (g c)) :
    ∃ (Y : Pn × Fin (r + 2) → FF r) (M : Fin r × Bool → ℤ), Layers LA ty y g Y M := by
  classical
  -- 1. the bounds
  obtain ⟨La1, L0, hL⟩ := far_pos LA hLA
  obtain ⟨Q, Q0, hQ⟩ : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ a b, |tag b (y a)| ≤ Q := by
    obtain ⟨u, hu⟩ := (Set.finite_range fun p : Pn × Bool => |tag p.2 (y p.1)|).bddAbove
    exact ⟨max u 0, le_max_right _ _, fun a b => (hu ⟨(a, b), rfl⟩).trans (le_max_left _ _)⟩
  -- 2. directions, rho, arcs
  obtain ⟨c, t, hc, ht, hn, hct, htt, hca⟩ := dirs (r + 2)
  obtain ⟨ρ, ⟨gap, far⟩, hρ⟩ : ∃ ρ : ℕ, ((∀ i l, l ≠ i → 1 < (ρ : ℝ) ^ 2 * (1 - (c i * c l + t i * t l))) ∧ ∀ i, La1 + 2 * Q < ρ * c i ∧ La1 + 2 * Q < ρ * t i) ∧ 1 ≤ ρ := by
    refine Filter.Eventually.exists (f := Filter.atTop) (Filter.Eventually.and (Filter.Eventually.and ?_ ?_) (Filter.eventually_ge_atTop 1))
    · simp only [Filter.eventually_all]
      intro i l hl
      have := big (e := 1 - (c i * c l + t i * t l)) (Δ := 0) (by linarith [hct i l hl]) (Or.inl (by linarith [hct i l hl])) 1 0
      simpa using this
    · rw [Filter.eventually_all]
      intro i
      exact ((tendsto_natCast_atTop_atTop.atTop_mul_const (hc i)).eventually_gt_atTop _).and ((tendsto_natCast_atTop_atTop.atTop_mul_const (ht i)).eventually_gt_atTop _)
  have ρ0 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  choose P Pinj hP using fun (a : Pn) (S : Finset (Fin r)) (i : Fin (r + 2)) => arcB (ty a) (y a) (hy a) (halg a) (hrat a) c t hc ht hn hca hρ gap far S i
  -- 3. ka
  obtain ⟨ka, ⟨E1, E2, E3⟩, hka⟩ : ∃ ka : ℕ, ((∀ d a i, 0 < ev (g d) (steep (ty a) (y a) ka ρ (c i) (t i) (slp r i))) ∧
      (∀ a a' i, a ≠ a' → 0 < ev (y a) (steep (ty a') (y a') ka ρ (c i) (t i) (slp r i))) ∧
      ∀ a S i k a' i', a ≠ a' → 0 < ev (fib (cl (ty a) (y a) ka (P a S i k)).1 (cl (ty a) (y a) ka (P a S i k)).2 S) (steep (ty a') (y a') ka ρ (c i') (t i') (slp r i'))) ∧ 1 ≤ ka := by
    refine Filter.Eventually.exists (f := Filter.atTop) (Filter.Eventually.and (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)) (Filter.eventually_ge_atTop 1))
    · simp only [Filter.eventually_all]
      intro d a i
      have k : (g d).1 0 ^ 2 ≤ (g d).1 1 ∧ (g d).1 2 ^ 2 ≤ (g d).1 3 := ⟨(hg d).1.le, (hg d).2.1.le⟩
      refine steep_large _ _ _ _ _ _ (hn i) _ (kk_tag k _) (kk_tag k _) (Or.inl (sub_pos.2 ?_))
      cases ty a
      · exact (hg d).2.1
      · exact (hg d).1
    · simp only [Filter.eventually_all]
      intro a a' i h
      refine steep_large _ _ _ _ _ _ (hn i) _ (kk_tag (Pin.kk (hy a)) _) (kk_tag (Pin.kk (hy a)) _) ?_
      by_cases hb : ty a = ty a'
      · refine Or.inr (sub_ne_zero.2 ?_)
        have := htag a a' h hb
        rwa [hb] at this
      · refine Or.inl (sub_pos.2 ?_)
        have h1 := hy a
        cases h2 : ty a <;> cases h3 : ty a' <;> rw [h2] at h1 <;> rw [h2, h3] at hb
        · exact absurd rfl hb
        · exact (h1.2.1 rfl).2
        · exact (h1.1 rfl).2
        · exact absurd rfl hb
    · simp only [Filter.eventually_all]
      intro a S i k a' i' h
      refine steep_cells _ _ _ _ _ _ _ _ _ (hn i') i' (htag a a' h) fun _ e => ?_
      have h1 := (hP a S i k).2.2.1
      have h2 := abs_le.1 (hQ a (ty a'))
      have h3 := abs_le.1 (hQ a' (ty a'))
      linarith
  have ka0 : (0 : ℝ) < ka := by exact_mod_cast hka
  obtain ⟨Y, hY⟩ : ∃ Y : Pn × Fin (r + 2) → FF r, ∀ a i, Y (a, i) = steep (ty a) (y a) ka ρ (c i) (t i) (slp r i) := ⟨fun p => steep (ty p.1) (y p.1) ka ρ (c p.2) (t p.2) (slp r p.2), fun _ _ => rfl⟩
  have Ypos : ∀ p, 0 < (Y p).1 2 ∧ 0 < (Y p).1 4 := fun p => by rw [show p = (p.1, p.2) from rfl, hY]; exact steep_pos _ _ ka0 _ _ _ _
  -- the cells of the steep caps
  obtain ⟨cx, hcx⟩ : ∃ cx : Pn → Finset (Fin r) → Fin (r + 2) → Fin 5 → ℝ × ℝ, ∀ a S i k, cx a S i k = cl (ty a) (y a) ka (P a S i k) := ⟨_, fun _ _ _ _ => rfl⟩
  -- 4. the linking caps
  obtain ⟨Q2, -, hQ2⟩ := far_pos (Sum.elim LA Y) (by rintro (i | p); exacts [hLA i, Ypos p])
  obtain ⟨Qx, x1, x2, x3⟩ : ∃ Qx : ℝ, (∀ d, (g d).1 0 ≤ Qx) ∧ (∀ a, (y a).1 0 ≤ Qx) ∧ ∀ a S i k, (cx a S i k).1 ≤ Qx := by
    obtain ⟨u1, h1⟩ := (Set.finite_range fun d => (g d).1 0).bddAbove
    obtain ⟨u2, h2⟩ := (Set.finite_range fun a => (y a).1 0).bddAbove
    obtain ⟨u3, h3⟩ := (Set.finite_range fun p : Pn × Finset (Fin r) × Fin (r + 2) × Fin 5 => (cx p.1 p.2.1 p.2.2.1 p.2.2.2).1).bddAbove
    exact ⟨max u1 (max u2 u3), fun d => (h1 ⟨d, rfl⟩).trans (le_max_left _ _), fun a => (h2 ⟨a, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
      fun a S i k => (h3 ⟨(a, S, i, k), rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max Q2 Qx + 3)
  have N2 : Q2 + 3 < N := lt_of_le_of_lt (by linarith [le_max_left Q2 Qx]) hN
  have Nx : Qx + 3 < N := lt_of_le_of_lt (by linarith [le_max_right Q2 Qx]) hN
  obtain ⟨M, hM⟩ : ∃ M : Fin r × Bool → ℤ, ∀ p, M p = N + 5 * (2 * (p.1 : ℕ) + if p.2 then 1 else 0) := ⟨_, fun _ => rfl⟩
  have MN : ∀ p, (N : ℝ) ≤ M p := fun p => by
    have : (N : ℤ) ≤ M p := by rw [hM]; split_ifs <;> omega
    exact_mod_cast this
  have sep : ∀ p p', p ≠ p' → (5 : ℝ) ≤ |(M p : ℝ) - M p'| := fun p p' h => by
    have : (5 : ℤ) ≤ |M p - M p'| := by
      obtain ⟨j, b⟩ := p
      obtain ⟨j', b'⟩ := p'
      have h' : ¬ ((j : ℕ) = j' ∧ b = b') := fun e => h (Prod.ext (Fin.ext e.1) e.2)
      rw [hM, hM, le_abs]
      cases b <;> cases b' <;> simp at h' ⊢ <;> omega
    exact_mod_cast this
  have lk : ∀ (q : Pt r) p, q.1 0 ^ 2 ≤ q.1 1 ∧ q.1 2 ^ 2 ≤ q.1 3 → (∀ j, 0 ≤ q.2 j) → q.1 0 ≤ Qx → 0 < ev q (lnk (M p) p.1) := fun q p h1 h2 h3 => by
    refine lnk_pos h1.1 h1.2 (h2 _) ?_
    have := MN p
    rw [abs_sub_comm]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  have fk : ∀ (x z : ℝ) (S : Finset (Fin r)), (fib x z S).1 0 ^ 2 ≤ (fib x z S).1 1 ∧ (fib x z S).1 2 ^ 2 ≤ (fib x z S).1 3 := fun x z S => by simp [fib]
  have fs : ∀ (x z : ℝ) (S : Finset (Fin r)) j, 0 ≤ (fib x z S).2 j := fun x z S j => by simp only [fib]; split_ifs <;> norm_num
  -- the cells of the steep caps, all signs
  have C1 : ∀ a S i k, ev (fib (cx a S i k).1 (cx a S i k).2 S) (Y (a, i)) = 0 ∧ ∀ k', k' ≠ .inr (.inl (a, i)) → 0 < ev (fib (cx a S i k).1 (cx a S i k).2 S) (allC LA Y M k') := by
    intro a S i k
    obtain ⟨h1, h2, h3, -⟩ := hP a S i k
    refine ⟨by rw [hcx, hY, steep_cl _ _ ka0.ne' _ _ _ (hn i)]; exact h1, ?_⟩
    rintro (j | ⟨a', i'⟩ | p) hk
    · refine hL j _ _ S ?_
      have e := cl_tag' (ty a) (y a) ka (P a S i k) S
      rw [← hcx, fib_tag] at e
      have h4 := abs_le.1 (hQ a (!ty a))
      have h5 : La1 ≤ |tag (!ty a) (y a) + (P a S i k).2| := le_trans (by linarith) (le_abs_self _)
      rw [← e] at h5
      cases hb : ty a <;> rw [hb] at h5
      · exact Or.inl (by simpa using h5)
      · exact Or.inr (by simpa using h5)
    · show 0 < ev _ (Y (a', i'))
      by_cases ha : a = a'
      · subst ha
        have hi : i' ≠ i := fun e => hk (by rw [e])
        rw [hcx, hY, steep_cl _ _ ka0.ne' _ _ _ (hn i')]
        exact h2 i' hi
      · rw [hcx, hY]; exact E3 a S i k a' i' ha
    · exact lk _ p (fk _ _ _) (fs _ _ _) (by simpa [fib] using x3 a S i k)
  -- the cells of the linking caps, all signs
  have C2 : ∀ p S i, ev (fib (sq (M p) 0 (if p.1 ∈ S then 1 else 2) i).1 (sq (M p) 0 (if p.1 ∈ S then 1 else 2) i).2 S) (lnk (M p) p.1) = 0 ∧
      ∀ k, k ≠ .inr (.inr p) → 0 < ev (fib (sq (M p) 0 (if p.1 ∈ S then 1 else 2) i).1 (sq (M p) 0 (if p.1 ∈ S then 1 else 2) i).2 S) (allC LA Y M k) := by
    intro p S i
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = if p.1 ∈ S then 1 else 2 := ⟨_, rfl⟩
    rw [← hR]
    have R2 : 0 ≤ R ∧ R ≤ 2 := by rw [hR]; split_ifs <;> norm_num
    have xx : |(sq (M p) 0 R i).1 - M p| ≤ 2 := by
      fin_cases i <;> simp [sq, abs_of_nonneg R2.1, R2.2]
    have xx' := abs_le.1 xx
    have mp := MN p
    refine ⟨?_, ?_⟩
    · have h1 := circ_sq (M p) 0 R i
      rw [circ_apply] at h1
      rw [lnk_val]
      simp only [fib, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      by_cases h : p.1 ∈ S
      · rw [ite_eq_left h] at hR ⊢; rw [hR] at h1 ⊢; linear_combination h1
      · rw [ite_eq_right h] at hR ⊢; rw [hR] at h1 ⊢; linear_combination h1
    · have fr : Q2 ≤ |(sq (M p) 0 R i).1| := le_trans (by linarith) (le_abs_self _)
      rintro (j | q | p') hk
      · exact hQ2 (.inl j) _ _ S (Or.inl fr)
      · exact hQ2 (.inr q) _ _ S (Or.inl fr)
      · refine lnk_pos (fk _ _ _).1 (fk _ _ _).2 (fs _ _ _ _) ?_
        have h1 := sep p p' fun e => hk (by rw [e])
        have h2 : |(M p : ℝ) - M p'| ≤ |(sq (M p) 0 R i).1 - M p| + |(sq (M p) 0 R i).1 - M p'| := by
          have := abs_sub_abs_le_abs_sub (M p : ℝ) (M p')
          have := abs_sub_le (M p : ℝ) (sq (M p) 0 R i).1 (M p')
          rwa [abs_sub_comm (M p : ℝ) (sq (M p) 0 R i).1] at this
        show 2 < |(sq (M p) 0 R i).1 - M p'|
        linarith
  refine ⟨Y, M, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, C2⟩
  · rintro (p | p)
    · exact Ypos p
    · simp [allC, lnk]
  · rintro d (⟨a, i⟩ | p)
    · show 0 < ev _ (Y (a, i))
      rw [hY]; exact E1 d a i
    · exact lk _ p ⟨(hg d).1.le, (hg d).2.1.le⟩ (fun j => ((hg d).2.2 j).1.le) (x1 d)
  · intro a i
    rw [hY]; exact steep_zero (hy a) _ _ _ _ (hn i) _
  · intro a b i h
    rw [hY]; exact E2 a b i h
  · intro a p
    exact lk _ p (Pin.kk (hy a)) (fun j => ((hy a).2.2 j).1.le) (x2 a)
  · rintro (⟨a, i⟩ | p)
    · refine ⟨Fin 5 ⊕ Fin r, inferInstance, Sum.elim (fun k => (cx a ∅ i k).1) (fun j => (cx a {j} i 0).1), Sum.elim (fun k => (cx a ∅ i k).2) (fun j => (cx a {j} i 0).2),
        Sum.elim (fun _ => ∅) (fun j => {j}), ?_, fun w hw => ?_⟩
      · have al : ∀ S k, IsAlgebraic ℚ (cx a S i k).1 ∧ ∃ q : ℚ, (cx a S i k).2 = q := fun S k => by rw [hcx]; exact (hP a S i k).2.2.2 ka
        rintro (k | j)
        · exact ⟨(al ∅ k).1, (al ∅ k).2, C1 a ∅ i k⟩
        · exact ⟨(al {j} 0).1, (al {j} 0).2, C1 a {j} i 0⟩
      · have e2 : (Y (a, i)).2 = slp r i := by rw [hY]; rfl
        obtain ⟨l, hl⟩ := rim_rank (f := (Y (a, i)).1) (b := (Y (a, i)).2) (Ypos _).1 (Ypos _).2 (cx a ∅ i)
          (by rw [show cx a ∅ i = cl (ty a) (y a) ka ∘ P a ∅ i from funext fun k => hcx a ∅ i k]; exact (cl_inj ka0.ne').comp (Pinj a ∅ i))
          (fun k => by have := (C1 a ∅ i k).1; rw [ev_fib, TL_apply] at this; simpa using this) (fun j => cx a {j} i 0)
          (fun j => by have := (C1 a {j} i 0).1; rw [ev_fib, TL_apply] at this; simpa using this) w (fun k => hw (.inl k)) (fun j => hw (.inr j))
        exact ⟨l, hl⟩
    · refine ⟨Fin 4 × Finset (Fin r), inferInstance, fun q => (sq (M p) 0 (if p.1 ∈ q.2 then 1 else 2) q.1).1, fun q => (sq (M p) 0 (if p.1 ∈ q.2 then 1 else 2) q.1).2,
        fun q => q.2, fun q => ⟨?_, ?_, C2 p q.2 q.1⟩, fun w hw => ⟨w.1 2, ?_⟩⟩
      · have aM : IsAlgebraic ℚ (M p : ℝ) := isAlgebraic_intCast (M p)
        have aR : IsAlgebraic ℚ (if p.1 ∈ q.2 then (1 : ℝ) else 2) := by
          split_ifs; exacts [isAlgebraic_one, by exact_mod_cast isAlgebraic_natCast (R := ℚ) (A := ℝ) 2]
        obtain ⟨i, S⟩ := q
        fin_cases i
        exacts [aM.add aR, aM.sub aR, aM, aM]
      · obtain ⟨i, S⟩ := q
        have : ∃ q : ℚ, (if p.1 ∈ S then (1 : ℝ) else 2) = q := by split_ifs; exacts [⟨1, by norm_num⟩, ⟨2, by norm_num⟩]
        obtain ⟨q, hq⟩ := this
        fin_cases i
        · exact ⟨0, by simp [sq]⟩
        · exact ⟨0, by simp [sq]⟩
        · exact ⟨q, by simp [sq, hq]⟩
        · exact ⟨-q, by simp [sq, hq]⟩
      · have w0 : w.1 = w.1 2 • circ (M p) 0 2 := four two_pos _ fun i => by
          have := hw (i, ∅)
          rw [ev_fib, TL_apply] at this
          simpa using this
        refine Prod.ext (w0.trans ?_) (funext fun j => ?_)
        · show _ = w.1 2 • (![(M p : ℝ) ^ 2 - 4, -2 * M p, 1, 0, 1] : F5)
          congr 1
          ext m; fin_cases m <;> simp [circ]; norm_num
        · have := hw (0, {j})
          rw [ev_fib, TL_apply, w0, map_smul, circ_apply, Finset.sum_singleton] at this
          show w.2 j = w.1 2 * ((3 : ℝ) • (Pi.single p.1 1 : Fin r → ℝ)) j
          by_cases hj : p.1 = j
          · subst hj
            simp [sq] at this ⊢; linarith
          · simp [hj, sq] at this
            have hj' : j ≠ p.1 := fun e => hj e.symm
            simp [hj', this]
  · intro a H h1 h2
    exact pin_det (hy a) ρ0 c t hn htt H h1 fun i => by rw [← hY]; exact h2 i
  · intro j e
    have := sep (j, false) (j, true) (by simp)
    rw [e] at this; norm_num at this

end PT4.Dim.Lay
