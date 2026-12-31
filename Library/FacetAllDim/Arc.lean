/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetAllDim.Rim

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The free arcs of the tilted steep caps, in the scaled coordinates of one pin.

n_l = (c_l,t_l), l in K, are different unit vectors with positive coordinates; G_l(P) = |P|^2 - 2 rho n_l.P - de + u_l, |u_l| <= 1, de > 0. The zeros of G_i are the circle with the centre rho n_i and the radius R, R^2 = rho^2 + de - u_i. Its point P* = (rho+R) n_i satisfies G_l(P*) = G_l(P*) - G_i(P*) = 2 rho (rho+R)(1 - n_i.n_l) + u_l - u_i > 0 for l /= i, if rho^2 (1 - n_i.n_l) > 1. Near P* the circle is the graph of xi = rho c_i + sqrt(R^2 - (ze - rho t_i)^2). By continuity G_l > 0 (l /= i) and both coordinates are > La on this graph for all ze near the second coordinate of P*; so one can take five numbers ze there with ze + be rational.

4. FREE ARCS. Put xi = ka (x-x0), ze = z-z0. At the cells of one corner Y_l is |P|^2 - 2 rho n_l.P - de + u_l, P = (xi,ze), n_l = (c_l,t_l), de = Z0 - z0^2 > 0, |u_l| <= 1; ka does not occur. The zeros of Y_i are the circle with the centre rho n_i and R^2 = rho^2 + de - u_i. At P* = (rho+R) n_i, for l /= i: Y_l(P*) = Y_l(P*) - Y_i(P*) = 2 rho (rho+R)(1 - n_i.n_l) + u_l - u_i > 0 if rho^2 (1 - n_i.n_l) > 1. So an arc about P* is outside all other circles, at EACH corner. Both coordinates of P* are > rho min(c_i,t_i), so as large as one likes. Near P* the circle is a graph over each axis. So there are five cells on the arc with rational z and algebraic x: for type 1 take ze + z0 rational and solve for xi; for type 2 take the thin coordinate xi rational (z = z0 + xi/ka, z0 rational) and solve for the other one.

Notes on the statements. Finite K, all l at once; the five points are different; the first coordinate is algebraic if the data are.

=== STATEMENTS
* arc : Finitely many unit vectors n_l = (c_l,t_l) with positive coordinates and G_l(P) = |P|^2 - 2 rho n_l.P - de + u_l with |u_l| <= 1, de > 0, rho >= 1, rho^2 (1 - n_i.n_l) > 1 for l /= i, and La < rho c_l, rho t_l for all l. For each i and each number be there are five different points at which G_i = 0, all other G_l > 0, both coordinates are > La, the second coordinate plus be is rational, and the first coordinate is algebraic if all data are.
* dirs : For each N there are N different unit vectors with positive algebraic coordinates and different second coordinates.
-/

/-! # Facet all dim: arc

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Dim.Lay

/-- the steep cap with the tilt (c,t) at the fibre points of one level, in the coordinates of the pin -/
def GG (ρ δ c t u : ℝ) (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2 - 2 * ρ * (c * p.1 + t * p.2) - δ + u

theorem alg_sqrt {x : ℝ} (h : IsAlgebraic ℚ x) : IsAlgebraic ℚ (Real.sqrt x) := by
  rcases le_total 0 x with h0 | h0
  · refine IsAlgebraic.of_pow (n := 2) two_pos ?_
    rwa [Real.sq_sqrt h0]
  · rw [Real.sqrt_eq_zero_of_nonpos h0]; exact isAlgebraic_zero

theorem arc {K : Type} [Finite K] (c t u : K → ℝ) (hc : ∀ i, 0 < c i) (ht : ∀ i, 0 < t i) (hn : ∀ i, c i ^ 2 + t i ^ 2 = 1) (hu : ∀ i, |u i| ≤ 1)
    {ρ δ La : ℝ} (hρ : 1 ≤ ρ) (hδ : 0 < δ) (gap : ∀ i l, l ≠ i → 1 < ρ ^ 2 * (1 - (c i * c l + t i * t l))) (far : ∀ i, La < ρ * c i ∧ La < ρ * t i) (β : ℝ) (i : K) :
    ∃ p : Fin 5 → ℝ × ℝ, Function.Injective p ∧ ∀ k, GG ρ δ (c i) (t i) (u i) (p k) = 0 ∧ (∀ l, l ≠ i → 0 < GG ρ δ (c l) (t l) (u l) (p k)) ∧
      La < (p k).1 ∧ La < (p k).2 ∧ (∃ q : ℚ, (p k).2 + β = q) ∧
      (IsAlgebraic ℚ ρ → IsAlgebraic ℚ δ → IsAlgebraic ℚ (c i) → IsAlgebraic ℚ (t i) → IsAlgebraic ℚ (u i) → IsAlgebraic ℚ β → IsAlgebraic ℚ (p k).1) := by
  have uu := fun l => abs_le.1 (hu l)
  have r2 : 0 < ρ ^ 2 + δ - u i := by nlinarith [(uu i).2]
  obtain ⟨R, hR, hRR⟩ : ∃ R : ℝ, 0 < R ∧ R ^ 2 = ρ ^ 2 + δ - u i := ⟨Real.sqrt _, Real.sqrt_pos.2 r2, Real.sq_sqrt r2.le⟩
  let φ : ℝ → ℝ := fun s => ρ * c i + Real.sqrt (ρ ^ 2 + δ - u i - (s - ρ * t i) ^ 2)
  have hφ : Continuous φ := by simp only [φ]; fun_prop
  obtain ⟨T, hT⟩ : ∃ T, T = (ρ + R) * t i := ⟨_, rfl⟩
  have e1 : ρ ^ 2 + δ - u i - (T - ρ * t i) ^ 2 = (R * c i) ^ 2 := by rw [← hRR, hT]; linear_combination -R ^ 2 * hn i
  have φT : φ T = (ρ + R) * c i := by
    simp only [φ]; rw [e1, Real.sqrt_sq (mul_pos hR (hc i)).le]; ring
  have ev1 : ∀ᶠ s in nhds T, 0 < ρ ^ 2 + δ - u i - (s - ρ * t i) ^ 2 := by
    have hc1 : Continuous fun s : ℝ => ρ ^ 2 + δ - u i - (s - ρ * t i) ^ 2 := by fun_prop
    exact (hc1.tendsto T).eventually (lt_mem_nhds (by rw [e1]; exact pow_pos (mul_pos hR (hc i)) 2))
  have ev2 : ∀ᶠ s in nhds T, ∀ l, l ≠ i → 0 < GG ρ δ (c l) (t l) (u l) (φ s, s) := by
    rw [Filter.eventually_all]
    intro l
    by_cases hl : l = i
    · exact Filter.Eventually.of_forall fun s h => absurd hl h
    have hc2 : Continuous fun s : ℝ => GG ρ δ (c l) (t l) (u l) (φ s, s) := by simp only [GG]; fun_prop
    refine ((hc2.tendsto T).eventually (lt_mem_nhds ?_)).mono fun s h _ => h
    show 0 < GG ρ δ (c l) (t l) (u l) (φ T, T)
    rw [φT, hT]
    have g0 := gap i l hl
    have g1 : 0 < 1 - (c i * c l + t i * t l) := by
      by_contra h
      nlinarith [sq_nonneg ρ]
    have g2 : 0 < ρ * R * (1 - (c i * c l + t i * t l)) := by positivity
    have : GG ρ δ (c l) (t l) (u l) ((ρ + R) * c i, (ρ + R) * t i) = 2 * (ρ ^ 2 * (1 - (c i * c l + t i * t l))) + 2 * (ρ * R * (1 - (c i * c l + t i * t l))) + u l - u i := by
      simp only [GG]; linear_combination (ρ + R) ^ 2 * hn i + hRR
    rw [this]
    linarith [(uu i).2, (uu l).1]
  have ev3 : ∀ᶠ s in nhds T, La < φ s := by
    refine (hφ.tendsto T).eventually (lt_mem_nhds ?_)
    rw [φT]; nlinarith [(far i).1, mul_pos hR (hc i)]
  have ev4 : ∀ᶠ s in nhds T, La < s := lt_mem_nhds (by rw [hT]; nlinarith [(far i).2, mul_pos hR (ht i)])
  obtain ⟨ε, he, H⟩ := Metric.eventually_nhds_iff.1 (ev1.and (ev2.and (ev3.and ev4)))
  choose q q1 q2 using fun k : Fin 5 => exists_rat_btwn (show T + β + ε * ((k : ℕ) : ℝ) / 6 < T + β + ε * (((k : ℕ) : ℝ) + 1) / 6 by
    have : ε * (((k : ℕ) : ℝ) + 1) / 6 = ε * ((k : ℕ) : ℝ) / 6 + ε / 6 := by ring
    linarith)
  have mono : StrictMono q := fun a b hab => by
    have h1 : (((a : ℕ) : ℝ) + 1) ≤ ((b : ℕ) : ℝ) := by exact_mod_cast hab
    have h2 := mul_le_mul_of_nonneg_left h1 he.le
    have := q2 a
    have := q1 b
    have : (q a : ℝ) < q b := by linarith
    exact_mod_cast this
  refine ⟨fun k => (φ (q k - β), q k - β), fun a b hab => mono.injective ?_, fun k => ?_⟩
  · have := (Prod.ext_iff.1 hab).2
    simp only [sub_left_inj, Rat.cast_inj] at this
    exact this
  have near : dist ((q k : ℝ) - β) T < ε := by
    rw [Real.dist_eq, abs_lt]
    have k0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
    have k4 : ((k : ℕ) : ℝ) + 1 ≤ 5 := by
      have : (k : ℕ) + 1 ≤ 5 := k.2
      exact_mod_cast this
    have h1 := mul_nonneg he.le k0
    have h2 := mul_le_mul_of_nonneg_left k4 he.le
    have := q1 k
    have := q2 k
    constructor <;> linarith
  obtain ⟨h1, h2, h3, h4⟩ := H near
  refine ⟨?_, h2, h3, h4, ⟨q k, by simp⟩, fun a1 a2 a3 a4 a5 a6 => ?_⟩
  · have := Real.sq_sqrt h1.le
    simp only [GG, φ]
    linear_combination this - ρ ^ 2 * hn i
  · have aq : IsAlgebraic ℚ ((q k : ℝ)) := isAlgebraic_algebraMap (q k)
    exact (a1.mul a3).add (alg_sqrt ((((a1.pow 2).add a2).sub a5).sub (((aq.sub a6).sub (a1.mul a4)).pow 2)))

/-- r + 2 different directions with positive algebraic coordinates -/
theorem dirs (N : ℕ) : ∃ c t : Fin N → ℝ, (∀ i, 0 < c i) ∧ (∀ i, 0 < t i) ∧ (∀ i, c i ^ 2 + t i ^ 2 = 1) ∧ (∀ i l, l ≠ i → c i * c l + t i * t l < 1) ∧
    (∀ i l, l ≠ i → t i ≠ t l) ∧ ∀ i, IsAlgebraic ℚ (c i) ∧ IsAlgebraic ℚ (t i) := by
  let c : Fin N → ℝ := fun i => ((i : ℕ) + 1 : ℚ) / ((N : ℚ) + 1)
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have c0 : ∀ i, 0 < c i := fun i => by simp only [c]; positivity
  have c1 : ∀ i, c i < 1 := fun i => by
    simp only [c]; push_cast; rw [div_lt_one hN]
    have : (i : ℕ) < N := i.2
    have : ((i : ℕ) : ℝ) < N := by exact_mod_cast this
    linarith
  have inj : ∀ i l, l ≠ i → c i ≠ c l := fun i l h e => h (by
    simp only [c] at e; push_cast at e
    rw [div_left_inj' hN.ne', add_left_inj, Nat.cast_inj] at e
    exact (Fin.ext e).symm)
  have p0 : ∀ i, 0 < 1 - c i ^ 2 := fun i => by nlinarith [c0 i, c1 i]
  have ts : ∀ i, Real.sqrt (1 - c i ^ 2) ^ 2 = 1 - c i ^ 2 := fun i => Real.sq_sqrt (p0 i).le
  refine ⟨c, fun i => Real.sqrt (1 - c i ^ 2), c0, fun i => Real.sqrt_pos.2 (p0 i), fun i => by rw [ts]; ring, fun i l h => ?_, fun i l h e => ?_, fun i => ?_⟩
  · have := pow_pos (abs_pos.2 (sub_ne_zero.2 (inj i l h))) 2
    rw [sq_abs] at this
    nlinarith [ts i, ts l, sq_nonneg (Real.sqrt (1 - c i ^ 2) - Real.sqrt (1 - c l ^ 2))]
  · have := ts i
    rw [show Real.sqrt (1 - c i ^ 2) = Real.sqrt (1 - c l ^ 2) from e, ts l] at this
    exact inj i l h ((sq_eq_sq₀ (c0 i).le (c0 l).le).1 (by linarith))
  · have a : IsAlgebraic ℚ (c i) := by
      have h := isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (((i : ℕ) + 1 : ℚ) / ((N : ℚ) + 1))
      have e : c i = algebraMap ℚ ℝ (((i : ℕ) + 1 : ℚ) / ((N : ℚ) + 1)) := by simp [c]
      rwa [e]
    exact ⟨a, alg_sqrt (isAlgebraic_one.sub (a.pow 2))⟩

end PT4.Dim.Lay
