/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetAllDim.LayDef

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
D9 (rim rank) and the kernel of the four cells of a circle (for D11).

`conic`: f, g are combinations of 1, x, x^2, z, z^2, f has positive coefficients at x^2 and z^2, both are 0 at five different points. Then g is a multiple of f. Subtract from g the multiple of f that removes z^2: h = h0 + h1 x + h2 x^2 + h3 z is 0 at the five points. If h3 = 0 and h is not 0, then x takes at most two values and for each x the equation f = 0 has at most two roots z: at most four points. If h3 is not 0, then z = -(h0 + h1 x + h2 x^2)/h3, so the five x are different and are roots of h3^2 f(x,z(x)), of degree 4; its coefficients are 0: f4 h2^2 = 0, then f2 h3^2 + f4 h1^2 = 0, which is false.
`rim_rank`: the FF-part of w is l f by `conic`; the cell at the level e_j gives w_j = - l f(sg_j) = l b_j.
`four`: a combination that is 0 at (a+-R,b), (a,b+-R) is a multiple of (x-a)^2 + (z-b)^2 - R^2: linear equations.
`link_known`: `four` for the radii R and R'.

1. RIM RANK. f has positive coefficients at X and Z and is 0 at five different cells at the level 0; at the level e_j one cell with f + b_j = 0 is given. Then a w in FF_r that is 0 at these 5 + r cells is a multiple of (f,b). Subtract from the FF-part of w the multiple of f that removes z^2. What is left, h0 + h1 x + h2 x^2 + h3 z, is 0 at the five cells. h3 = 0: at most two x, for each at most two z, so at most four cells, or h = 0. h3 /= 0: z is a quadratic function of x, the five x are different roots of a polynomial of degree 4; its coefficients at x^4 and x^2 give h2 = 0 and f2 h3^2 + f4 h1^2 = 0, which is false.
6. LINKING CAPS ((5.8)). (x-m)^2 + z^2 - 4 + 3 s_j, two integers m for each j, 5 apart, all large. The four points at distance 2 (s_j = 0) and 1 (s_j = 1) in the directions of the axes suffice (`four`): integer cells. In the host b + N x, k + N z this gives (C2).

Notes on the statements. (5.5) says "the zeros of f are an ellipse"; here: positive coefficients at X and Z, and five different zeros are given. That covers each case in which (5.5) is used.

=== STATEMENTS
* conic : Two combinations f, g of 1, x, x^2, z, z^2, f with positive coefficients at x^2 and z^2, that are both 0 at five different points: g is a multiple of f.
* rim_rank : Let the FF-part f of a cap have positive coefficients at X and Z and be 0 at five different cells, and for each j let f + b_j be 0 at one cell. An element of FF r that is 0 at the five cells at the corner 0 and at the cell of j at the corner {j}, for each j, is a multiple of (f,b).
* four, link_known : a combination of 1, x, x^2, z, z^2 that is 0 at the four points (a +- R, b), (a, b +- R) is a multiple of (x-a)^2 + (z-b)^2 - R^2; so a linking cap is known from its eight cells in a base (`Known`).
* poly0 : a polynomial with more roots than its degree is 0
* quad2 : a quadratic equation has at most two roots
-/

/-! # Facet all dim: rim

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Dim.Lay

open PT4.Dim.Flo (Pt ev ev_apply Inner Pin tag AlgPt)

/-- a polynomial with more roots than its degree is 0 -/
theorem poly0 (n : ℕ) (a : ℕ → ℝ) (S : Finset ℝ) (h : ∀ x ∈ S, ∑ i ∈ Finset.range (n + 1), a i * x ^ i = 0) (hS : n < S.card) : ∀ i ≤ n, a i = 0 := by
  classical
  intro i hi
  let p : Polynomial ℝ := ∑ i ∈ Finset.range (n + 1), Polynomial.C (a i) * Polynomial.X ^ i
  have hp : p = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p S (fun x hx => ?_) (lt_of_le_of_lt ?_ hS)
    · rw [← Polynomial.coe_evalRingHom]; simp only [p, map_sum]; simpa using h x hx
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by simpa [Nat.lt_succ_iff] using hi)
  have := congrArg (Polynomial.lcoeff ℝ i) hp
  simp only [p, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, map_zero] at this
  simpa [Nat.lt_succ_iff, hi] using this

/-- a quadratic equation has at most two roots -/
theorem quad2 {a b c : ℝ} (S : Finset ℝ) (h : ∀ x ∈ S, a + b * x + c * x ^ 2 = 0) (hS : 2 < S.card) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have := poly0 2 (fun i => if i = 0 then a else if i = 1 then b else c) S (fun x hx => by
    simpa [Finset.sum_range_succ] using h x hx) hS
  exact ⟨by simpa using this 0 (by norm_num), by simpa using this 1 (by norm_num), by simpa using this 2 le_rfl⟩

theorem quart {a b c d e : ℝ} (S : Finset ℝ) (h : ∀ x ∈ S, a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4 = 0) (hS : 4 < S.card) : c = 0 ∧ e = 0 := by
  have := poly0 4 (fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else e) S (fun x hx => by
    simpa [Finset.sum_range_succ] using h x hx) hS
  exact ⟨by simpa using this 2 (by norm_num), by simpa using this 4 le_rfl⟩

theorem conic {f g : F5} (h2 : 0 < f 2) (h4 : 0 < f 4) (c : Fin 5 → ℝ × ℝ) (hc : Function.Injective c)
    (h0 : ∀ i, cellF (c i).1 (c i).2 f = 0) (g0 : ∀ i, cellF (c i).1 (c i).2 g = 0) : ∃ l : ℝ, g = l • f := by
  classical
  refine ⟨g 4 / f 4, ?_⟩
  obtain ⟨l, hl⟩ : ∃ l, l = g 4 / f 4 := ⟨_, rfl⟩
  have e4 : g 4 = l * f 4 := by rw [hl]; field_simp
  rw [← hl]
  simp only [cellF_apply] at h0 g0
  obtain ⟨a0, ha0⟩ : ∃ a, a = g 0 - l * f 0 := ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ a, a = g 1 - l * f 1 := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a, a = g 2 - l * f 2 := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ a, a = g 3 - l * f 3 := ⟨_, rfl⟩
  have H : ∀ i, a0 + a1 * (c i).1 + a2 * (c i).1 ^ 2 + a3 * (c i).2 = 0 := fun i => by
    rw [ha0, ha1, ha2, ha3]; linear_combination g0 i - l * h0 i - (c i).2 ^ 2 * e4
  have key : a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
    by_cases h3 : a3 = 0
    · subst h3
      by_contra hne
      have K : ∀ T : Finset (ℝ × ℝ), T = Finset.univ.image c → False := fun T hT => by
        have c5 : T.card = 5 := by rw [hT, Finset.card_image_of_injective _ hc]; simp
        have c2 : (T.image Prod.fst).card ≤ 2 := by
          by_contra hh
          have := quad2 (a := a0) (b := a1) (c := a2) (T.image Prod.fst) (fun x hx => by
            rw [hT, Finset.image_image] at hx
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
            simpa using H i) (not_le.1 hh)
          exact hne ⟨this.1, this.2.1, this.2.2, rfl⟩
        have := Finset.card_le_mul_card_image (f := Prod.fst) T 2 fun x _ => by
          by_contra hh
          have := quad2 (a := f 0 + x * f 1 + x ^ 2 * f 2) (b := f 3) (c := f 4) ((T.filter fun p => p.1 = x).image Prod.snd) (fun z hz => by
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
            obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
            rw [hT] at hp1
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp1
            rw [← hp2]
            linear_combination h0 i) (by
              rw [Finset.card_image_of_injOn]
              · exact not_le.1 hh
              · intro p hp q hq hpq
                exact Prod.ext ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hq).2.symm) hpq)
          exact h4.ne' this.2.2
        omega
      exact K _ rfl
    · exfalso
      have inj : Function.Injective fun i => (c i).1 := fun i j hij => by
        have hij : (c i).1 = (c j).1 := hij
        refine hc (Prod.ext hij ?_)
        have := H i; rw [hij] at this
        exact mul_left_cancel₀ h3 (by linear_combination this - H j)
      obtain ⟨q1, q2⟩ := quart (a := a3 ^ 2 * f 0 - f 3 * a3 * a0 + f 4 * a0 ^ 2) (b := a3 ^ 2 * f 1 - f 3 * a3 * a1 + f 4 * (2 * a0 * a1))
        (c := a3 ^ 2 * f 2 - f 3 * a3 * a2 + f 4 * (a1 ^ 2 + 2 * a0 * a2)) (d := f 4 * (2 * a1 * a2)) (e := f 4 * a2 ^ 2)
        (Finset.univ.image fun i => (c i).1) (fun x hx => by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
          have hz : a3 * (c i).2 = -(a0 + a1 * (c i).1 + a2 * (c i).1 ^ 2) := by linear_combination H i
          linear_combination a3 ^ 2 * h0 i - (a3 * f 3 + f 4 * (a3 * (c i).2 - (a0 + a1 * (c i).1 + a2 * (c i).1 ^ 2))) * hz) (by
          rw [Finset.card_image_of_injective _ inj]; simp)
      have z2 : a2 = 0 := by
        rcases mul_eq_zero.1 q2 with h | h
        · exact absurd h h4.ne'
        · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
      rw [z2] at q1
      have : 0 < a3 ^ 2 * f 2 := by positivity
      have : 0 ≤ f 4 * a1 ^ 2 := by positivity
      linarith
  obtain ⟨k0, k1, k2, k3⟩ := key
  ext i
  fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linarith
  · linarith
  · linarith
  · linarith
  · exact e4

/-- D9 = (5.5) RIM RANK -/
theorem rim_rank {r : ℕ} {f : F5} {b : Fin r → ℝ} (h2 : 0 < f 2) (h4 : 0 < f 4) (c : Fin 5 → ℝ × ℝ) (hc : Function.Injective c)
    (h0 : ∀ i, cellF (c i).1 (c i).2 f = 0) (e : Fin r → ℝ × ℝ) (he : ∀ j, cellF (e j).1 (e j).2 f + b j = 0) (w : FF r)
    (w0 : ∀ i, ev (fib (c i).1 (c i).2 ∅) w = 0) (w1 : ∀ j, ev (fib (e j).1 (e j).2 {j}) w = 0) : ∃ l : ℝ, w = l • (f, b) := by
  simp only [ev_fib, TL_apply, Finset.sum_empty, Finset.sum_singleton, add_zero] at w0 w1
  obtain ⟨l, hl⟩ := conic h2 h4 c hc h0 w0
  refine ⟨l, Prod.ext hl (funext fun j => ?_)⟩
  have := w1 j
  rw [hl, map_smul, smul_eq_mul] at this
  show w.2 j = l * b j
  linear_combination this - l * he j

/-- the circle with the centre (a,b) and the radius R -/
def circ (a b R : ℝ) : F5 := ![a ^ 2 + b ^ 2 - R ^ 2, -2 * a, 1, -2 * b, 1]

theorem circ_apply (a b R x z : ℝ) : cellF x z (circ a b R) = (x - a) ^ 2 + (z - b) ^ 2 - R ^ 2 := by
  rw [cellF_apply]; simp [circ]; ring

theorem circ_sq (a b R : ℝ) (i : Fin 4) : cellF (sq a b R i).1 (sq a b R i).2 (circ a b R) = 0 := by
  rw [circ_apply]; fin_cases i <;> simp [sq]

theorem four {a b R : ℝ} (hR : 0 < R) (g : F5) (h : ∀ i, cellF (sq a b R i).1 (sq a b R i).2 g = 0) : g = g 2 • circ a b R := by
  simp only [cellF_apply] at h
  have q0 := h 0
  have q1 := h 1
  have q2 := h 2
  have q3 := h 3
  simp only [sq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at q0 q1 q2 q3
  have e1 : g 1 = -2 * a * g 2 := mul_left_cancel₀ hR.ne' (by linear_combination (q0 - q1) / 2)
  have e3 : g 3 = -2 * b * g 4 := mul_left_cancel₀ hR.ne' (by linear_combination (q2 - q3) / 2)
  have e4 : g 4 = g 2 := mul_left_cancel₀ (pow_ne_zero 2 hR.ne') (by linear_combination (q2 + q3) / 2 - (q0 + q1) / 2)
  rw [e4] at e3
  have e0 : g 0 = g 2 * (a ^ 2 + b ^ 2 - R ^ 2) := by
    rw [e1, e3, e4] at q0; linear_combination q0
  ext i
  fin_cases i <;> simp [circ, e0, e1, e3, e4] <;> ring

/-- D11: linking caps satisfy the clause `Known` of (C2), from eight valid cells -/
theorem link_known {n m r : ℕ} {κ Λ : Type} (B : Base n m κ) (L : Λ → FF r) (j : Fin r) {a b R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') {f : F5}
    (hf : f = ![a ^ 2 + b ^ 2 - R ^ 2, -2 * a, 1, -2 * b, 1])
    (h0 : ∀ i, ∃ t u, B.A t u = cellF (sq a b R i).1 (sq a b R i).2 ∧ ∀ S, j ∉ S → B.valid L t u S)
    (h1 : ∀ i, ∃ t u, B.A t u = cellF (sq a b R' i).1 (sq a b R' i).2 ∧ ∀ S, j ∈ S → B.valid L t u S) :
    B.Known L j f (R ^ 2 - R' ^ 2) := by
  have hf : f = circ a b R := hf
  have hf' : f + (R ^ 2 - R' ^ 2) • Dim.one = circ a b R' := by
    rw [hf]; ext i; fin_cases i <;> simp [circ, Dim.one]
  refine ⟨fun g hg => ⟨g 2, ?_⟩, fun g hg => ⟨g 2, ?_⟩⟩
  · rw [hf]
    refine four hR g fun i => ?_
    obtain ⟨t, u, e, v⟩ := h0 i
    rw [← e]
    exact hg t u (by rw [e, hf, circ_sq]) v
  · rw [hf']
    refine four hR' g fun i => ?_
    obtain ⟨t, u, e, v⟩ := h1 i
    rw [← e]
    exact hg t u (by rw [e, hf', circ_sq]) v

end PT4.Dim.Lay
