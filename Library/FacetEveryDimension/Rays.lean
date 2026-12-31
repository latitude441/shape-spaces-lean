/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Frame
public import Library.FacetGeneric.Pins

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
PINS OF TYPE 1 NEAR THE RAYS: for numbers a c k, δ c k with the signs of `ConeFrame` there are integer places u, v and rational s such that the pins of c are zeros of the function c, the other functions are > 0 there, and the pins of c have full rank.
WORDS. The function c has the coefficients a c k / κ k and the value 0 at the place Qs R = (0, R; 0, R; 1/2, .., 1/2).
R = 1, κ = (1, 1, λ, λ; λ, ..). At the point (x, X, z, Z, s) = Qs 1 + t (δ0, δ1, λ δ2, λ δ3; λ δ_l) the function c' has the value t sum_k a c' k δ c k: 0 for c' = c, > 0 for the others. Since δ0 /= 0 there is t > 0 with 1 + t δ1 = t^2 δ0^2, that is X = x^2. For small λ: Z > z^2 and 0 < s < 1. Near this point: for (x, z, s) let Z be the zero of the function c (the coefficient of Z is > 0). All conditions are strict and continuous, so they hold near it, and near a rational point (ρ, ζ, σ). The r + 4 pins of c: x = ρ + n ε with different numbers n for all pins, z = ζ + ε for i = 3, s_l = σ_l + ε for i = l + 4. For small ε all conditions hold and all x are different. Rank: the pins 0, 1, 2 have three different x, so the part in x, X is 0; then the pins 3 and l + 4 give the coefficients of z and s_l. Scaling: x, z by N and X, Z by N^2, N a common multiple of the denominators, times 6. Then u, v are integers and |u - u'| >= 3.

Notes on the statements. No cited theorem.

=== STATEMENTS
* rays1 : Here d = r + 4 and the vectors are in R^(r+5), for any r >= 0. For finitely many functions c with the signs of the statement `ConeFrame` there are pins with integer places u, v and rational s such that the pins of c are zeros of c, all other functions are > 0 there, and the pins of c have full rank (`rays1`).
* ray_t : The ray meets X = x^2
* pins_gen : The rank of r + 4 pins
-/

/-! # Facet every dimension: rays

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Dm.W

open PT4.Dm

open PT4.Dim (F5 FF Ix)

variable {r : ℕ}

/-- the place of h0 -/
noncomputable def Qs (r : ℕ) (R : ℝ) : Dual ℝ (FF r) := pnt (0, R) (0, R) fun _ => 1 / 2

theorem pnt_o (p q : ℝ × ℝ) (τ : Fin r → ℝ) : pnt p q τ (PT4.Dim.one, 0) = 1 := by rw [pnt_all]; simp [PT4.Dim.one]

theorem Qs_one (R : ℝ) : Qs r R (PT4.Dim.one, 0) = 1 := pnt_o _ _ _

theorem pnt_mk0 (p q : ℝ × ℝ) (τ : Fin r → ℝ) (b : Fin 4 ⊕ Fin r → ℝ) :
    pnt p q τ (mk0 b) = p.1 * b (.inl 0) + p.2 * b (.inl 1) + q.1 * b (.inl 2) + q.2 * b (.inl 3) + ∑ l, τ l * b (.inr l) := by
  rw [pnt_all]
  show 0 + p.1 * b (.inl 0) + p.2 * b (.inl 1) + q.1 * b (.inl 2) + q.2 * b (.inl 3) + ∑ l, τ l * b (.inr l) = _
  ring

theorem wf_val (R : ℝ) (p q : ℝ × ℝ) (τ : Fin r → ℝ) (b : Fin 4 ⊕ Fin r → ℝ) :
    pnt p q τ (wf (Qs r R) b 0) = p.1 * b (.inl 0) + (p.2 - R) * b (.inl 1) + q.1 * b (.inl 2) + (q.2 - R) * b (.inl 3) + ∑ l, (τ l - 1 / 2) * b (.inr l) := by
  unfold wf
  rw [map_add, map_smul, pnt_o, Qs, pnt_mk0, pnt_mk0]
  simp only [sub_mul, Finset.sum_sub_distrib, smul_eq_mul]
  ring

/-- the unscaled factors -/
def κ1 (r : ℕ) (lm : ℝ) : Fin 4 ⊕ Fin r → ℝ := Sum.elim ![1, 1, lm, lm] fun _ => lm

/-- the height of the zero of w over (x, z, s) -/
noncomputable def Zf (w : FF r) (ξ : ℝ × ℝ × (Fin r → ℝ)) : ℝ := -(pnt (ξ.1, ξ.1 ^ 2) (ξ.2.1, 0) ξ.2.2 w) / w.1 4

theorem pnt_c (w : FF r) {Z : ℝ × ℝ × (Fin r → ℝ) → ℝ} (hZ : Continuous Z) : Continuous fun ξ : ℝ × ℝ × (Fin r → ℝ) => pnt (ξ.1, ξ.1 ^ 2) (ξ.2.1, Z ξ) ξ.2.2 w := by
  simp only [pnt_all]; fun_prop

theorem Zf_c (w : FF r) : Continuous (Zf w) := by unfold Zf; exact ((pnt_c w continuous_const).neg).div_const _

theorem pnt_Z (x z Z : ℝ) (s : Fin r → ℝ) (w : FF r) : pnt (x, x ^ 2) (z, Z) s w = pnt (x, x ^ 2) (z, 0) s w + Z * w.1 4 := by rw [pnt_all, pnt_all]; ring

theorem Zf_iff {w : FF r} (h : 0 < w.1 4) (ξ : ℝ × ℝ × (Fin r → ℝ)) (Z : ℝ) : Zf w ξ = Z ↔ pnt (ξ.1, ξ.1 ^ 2) (ξ.2.1, Z) ξ.2.2 w = 0 := by
  rw [pnt_Z, Zf, div_eq_iff h.ne']; constructor <;> intro e <;> linarith

/-- the conditions at a pin of c -/
def Good {C : Type} (w : C → FF r) (c : C) (ξ : ℝ × ℝ × (Fin r → ℝ)) : Prop :=
  ξ.2.1 ^ 2 < Zf (w c) ξ ∧ (∀ l, 0 < ξ.2.2 l ∧ ξ.2.2 l < 1) ∧ ∀ c', c' ≠ c → 0 < pnt (ξ.1, ξ.1 ^ 2) (ξ.2.1, Zf (w c) ξ) ξ.2.2 (w c')

theorem good_open {C : Type} [Finite C] {w : C → FF r} {c : C} {ξ : ℝ × ℝ × (Fin r → ℝ)} (h : Good w c ξ) : ∀ᶠ ξ' in 𝓝 ξ, Good w c ξ' := by
  obtain ⟨h1, h2, h3⟩ := h
  have cz := Zf_c (w c)
  refine (((show Continuous fun ξ : ℝ × ℝ × (Fin r → ℝ) => ξ.2.1 ^ 2 by fun_prop).tendsto ξ).eventually_lt (cz.tendsto ξ) h1).and ((eventually_all.2 fun l => ?_).and (eventually_all.2 fun c' => ?_))
  · have c0 : Continuous fun ξ : ℝ × ℝ × (Fin r → ℝ) => ξ.2.2 l := by fun_prop
    exact ((c0.tendsto ξ).eventually_const_lt (h2 l).1).and ((c0.tendsto ξ).eventually_lt_const (h2 l).2)
  · by_cases k : c' = c
    · exact Eventually.of_forall fun _ h => absurd k h
    · exact (((pnt_c (w c') cz).tendsto ξ).eventually_const_lt (h3 c' k)).mono fun _ h _ => h

theorem rat_pt {P : ℝ × ℝ × (Fin r → ℝ) → Prop} {ξ : ℝ × ℝ × (Fin r → ℝ)} (h : ∀ᶠ ξ' in 𝓝 ξ, P ξ') : ∃ (ρ ζ : ℚ) (σ : Fin r → ℚ), P ((ρ : ℝ), (ζ : ℝ), fun l => (σ l : ℝ)) := by
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 h
  have rat : ∀ x : ℝ, ∃ q : ℚ, |(q : ℝ) - x| < ε := fun x => by
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show x - ε < x + ε by linarith)
    exact ⟨q, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨ρ, h1⟩ := rat ξ.1
  obtain ⟨ζ, h2⟩ := rat ξ.2.1
  choose σ h3 using fun l => rat (ξ.2.2 l)
  refine ⟨ρ, ζ, σ, hε ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq]
  exact max_lt h1 (max_lt h2 ((dist_pi_lt_iff ε0).2 h3))

/-- the ray meets X = x^2 -/
theorem ray_t {a b : ℝ} (h : a ≠ 0) : ∃ t : ℝ, 0 < t ∧ 1 + t * b = (t * a) ^ 2 := by
  have a2 : 0 < a ^ 2 := by positivity
  have k : 0 ≤ b ^ 2 + 4 * a ^ 2 := by positivity
  have s2 := Real.sq_sqrt k
  have s1 : |b| < √(b ^ 2 + 4 * a ^ 2) := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have s0 := (abs_lt.1 s1).1
  refine ⟨(b + √(b ^ 2 + 4 * a ^ 2)) / (2 * a ^ 2), div_pos (by linarith) (by positivity), ?_⟩
  have : a ≠ 0 := h
  field_simp
  linear_combination (-1 : ℝ) * s2

/-- the rank of r + 4 pins -/
theorem pins_gen (w : FF r) (w4 : w.1 4 = 0) {ρ ζ ε : ℝ} (ε0 : ε ≠ 0) {σ : Fin r → ℝ} {x : Fin (r + 4) → ℝ} (hx : Function.Injective x)
    (h : ∀ i, pnt (x i, x i ^ 2) (ζ + if (i : ℕ) = 3 then ε else 0, 0) (fun l => σ l + if (i : ℕ) = l + 4 then ε else 0) w = 0) : w = 0 := by
  have ev : ∀ i, w.1 0 + x i * w.1 1 + x i ^ 2 * w.1 2 + ζ * w.1 3 + ∑ l, σ l * w.2 l + (if (i : ℕ) = 3 then ε else 0) * w.1 3 + ∑ l : Fin r, (if (i : ℕ) = l + 4 then ε else 0) * w.2 l = 0 := fun i => by
    have := h i
    rw [pnt_all] at this
    simp only [add_mul, Finset.sum_add_distrib] at this
    linear_combination this
  have z : ∀ i : Fin (r + 4), (i : ℕ) < 4 → ∑ l : Fin r, (if (i : ℕ) = l + 4 then ε else 0) * w.2 l = 0 := fun i hi =>
    Finset.sum_eq_zero fun l _ => by rw [ite_eq_right (by omega), zero_mul]
  obtain ⟨c, hc⟩ : ∃ c, c = w.1 0 + ζ * w.1 3 + ∑ l, σ l * w.2 l := ⟨_, rfl⟩
  have e : ∀ i : Fin (r + 4), (i : ℕ) < 3 → c + x i * w.1 1 + x i ^ 2 * w.1 2 = 0 := fun i hi => by
    have := ev i
    rw [z i (by omega), ite_eq_right (by omega)] at this
    rw [hc]; linear_combination this
  let i0 : Fin (r + 4) := ⟨0, by omega⟩
  let i1 : Fin (r + 4) := ⟨1, by omega⟩
  let i2 : Fin (r + 4) := ⟨2, by omega⟩
  have n01 : x i0 - x i1 ≠ 0 := sub_ne_zero.2 fun k => by have := congrArg Fin.val (hx k); simp [i0, i1] at this
  have n02 : x i0 - x i2 ≠ 0 := sub_ne_zero.2 fun k => by have := congrArg Fin.val (hx k); simp [i0, i2] at this
  have n12 : x i1 - x i2 ≠ 0 := sub_ne_zero.2 fun k => by have := congrArg Fin.val (hx k); simp [i1, i2] at this
  have e0 := e i0 (by simp [i0]); have e1 := e i1 (by simp [i1]); have e2 := e i2 (by simp [i2])
  have f1 : w.1 1 + (x i0 + x i1) * w.1 2 = 0 := mul_left_cancel₀ n01 (by linear_combination e0 - e1)
  have f2 : w.1 1 + (x i0 + x i2) * w.1 2 = 0 := mul_left_cancel₀ n02 (by linear_combination e0 - e2)
  have w2 : w.1 2 = 0 := mul_left_cancel₀ n12 (by linear_combination f1 - f2)
  have w1 : w.1 1 = 0 := by rw [w2] at f1; linarith
  have c0 : c = 0 := by rw [w1, w2] at e0; linarith
  have rest : ∀ i : Fin (r + 4), (if (i : ℕ) = 3 then ε else 0) * w.1 3 + ∑ l : Fin r, (if (i : ℕ) = l + 4 then ε else 0) * w.2 l = 0 := fun i => by
    have := ev i
    rw [w1, w2] at this
    rw [hc] at c0; linear_combination this - c0
  have w3 : w.1 3 = 0 := by
    have := rest ⟨3, by omega⟩
    rw [z _ (by simp), ite_eq_left rfl, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_left ε0
  have ws : ∀ l, w.2 l = 0 := fun l => by
    have := rest ⟨l + 4, by omega⟩
    rw [w3, mul_zero, zero_add, Finset.sum_eq_single l] at this
    · rw [ite_eq_left rfl] at this; exact (mul_eq_zero.1 this).resolve_left ε0
    · intro l' _ hl
      rw [ite_eq_right, zero_mul]
      intro k; exact hl (Fin.ext (by have k : (l : ℕ) + 4 = l' + 4 := k; omega))
    · intro k; exact absurd (Finset.mem_univ l) k
  have w0 : w.1 0 = 0 := by rw [hc, w3] at c0; simpa [ws] using c0
  refine Prod.ext (funext fun i => ?_) (funext ws)
  fin_cases i
  exacts [w0, w1, w2, w3, w4]

section

variable {C : Type} [Fintype C] {a δ : C → Fin 4 ⊕ Fin r → ℝ}

/-- the functions c, unscaled -/
noncomputable def w1f (a : C → Fin 4 ⊕ Fin r → ℝ) (lm : ℝ) (c : C) : FF r := wf (Qs r 1) (fun k => a c k / κ1 r lm k) 0

/-- PINS NEAR THE RAYS, unscaled, rational -/
theorem rays1 (h3 : ∀ c, 0 < a c (.inl 3)) (z : ∀ c, ∑ k, a c k * δ c k = 0) (p : ∀ c c', c' ≠ c → 0 < ∑ k, a c' k * δ c k) (hx : ∀ c, δ c (.inl 0) ≠ 0) :
    ∃ lm : ℚ, (0 : ℝ) < lm ∧ ∃ (x z : C × Fin (r + 4) → ℚ) (s : C × Fin (r + 4) → Fin r → ℚ), Function.Injective x ∧
      (∀ c (w : FF r), w.1 4 = 0 → (∀ i, pnt ((x (c, i) : ℝ), (x (c, i) : ℝ) ^ 2) ((z (c, i) : ℝ), 0) (fun l => (s (c, i) l : ℝ)) w = 0) → w = 0) ∧
      ∀ c i, Good (w1f a lm) c ((x (c, i) : ℝ), (z (c, i) : ℝ), fun l => (s (c, i) l : ℝ)) := by
  classical
  choose t t0 ht using fun c => ray_t (b := δ c (.inl 1)) (hx c)
  -- the factor
  obtain ⟨lm, l0, hl⟩ : ∃ q : ℚ, (0 : ℝ) < q ∧ ∀ c, ((q : ℝ) * (t c * δ c (.inl 2))) ^ 2 < 1 + q * (t c * δ c (.inl 3)) ∧ ∀ l, 0 < 1 / 2 + (q : ℝ) * (t c * δ c (.inr l)) ∧ 1 / 2 + (q : ℝ) * (t c * δ c (.inr l)) < 1 := by
    refine PT4.Fb.rat_ev (p := fun q => ∀ c, (q * (t c * δ c (.inl 2))) ^ 2 < 1 + q * (t c * δ c (.inl 3)) ∧ ∀ l, 0 < 1 / 2 + q * (t c * δ c (.inr l)) ∧ 1 / 2 + q * (t c * δ c (.inr l)) < 1) (nhdsWithin_le_nhds (eventually_all.2 fun c => ?_))
    have c1 : Continuous fun q : ℝ => (q * (t c * δ c (.inl 2))) ^ 2 := by fun_prop
    have c2 : Continuous fun q : ℝ => 1 + q * (t c * δ c (.inl 3)) := by fun_prop
    refine ((c1.tendsto 0).eventually_lt (c2.tendsto 0) (by simp)).and (eventually_all.2 fun l => ?_)
    have c3 : Continuous fun q : ℝ => 1 / 2 + q * (t c * δ c (.inr l)) := by fun_prop
    exact ((c3.tendsto 0).eventually_const_lt (by simp)).and ((c3.tendsto 0).eventually_lt_const (by norm_num))
  have w4 : ∀ c, 0 < (w1f a lm c).1 4 := fun c => by
    have : (w1f a lm c).1 4 = a c (.inl 3) / lm := co_wf (Qs r 1) _ 0 (.inl 3)
    rw [this]; exact div_pos (h3 c) l0
  -- the points on the rays
  let ξ : C → ℝ × ℝ × (Fin r → ℝ) := fun c => (t c * δ c (.inl 0), lm * (t c * δ c (.inl 2)), fun l => 1 / 2 + lm * (t c * δ c (.inr l)))
  have val : ∀ c c', pnt ((ξ c).1, (ξ c).1 ^ 2) ((ξ c).2.1, 1 + lm * (t c * δ c (.inl 3))) (ξ c).2.2 (w1f a lm c') = t c * ∑ k, a c' k * δ c k := fun c c' => by
    rw [w1f, wf_val, Fintype.sum_sum_type, Fin.sum_univ_four]
    show t c * δ c (.inl 0) * (a c' (.inl 0) / 1) + ((t c * δ c (.inl 0)) ^ 2 - 1) * (a c' (.inl 1) / 1) + lm * (t c * δ c (.inl 2)) * (a c' (.inl 2) / lm) + (1 + lm * (t c * δ c (.inl 3)) - 1) * (a c' (.inl 3) / lm) +
      ∑ l, (1 / 2 + lm * (t c * δ c (.inr l)) - 1 / 2) * (a c' (.inr l) / lm) = _
    have e : ∑ l, (1 / 2 + (lm : ℝ) * (t c * δ c (.inr l)) - 1 / 2) * (a c' (.inr l) / lm) = t c * ∑ l, a c' (.inr l) * δ c (.inr l) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by have := l0.ne'; field_simp; ring
    rw [e, ← ht c]
    have := l0.ne'
    field_simp
    ring
  have g0 : ∀ c, Good (w1f a lm) c (ξ c) := fun c => by
    have eZ : Zf (w1f a lm c) (ξ c) = 1 + lm * (t c * δ c (.inl 3)) := (Zf_iff (w4 c) _ _).2 (by rw [val, z, mul_zero])
    refine ⟨by rw [eZ]; exact (hl c).1, (hl c).2, fun c' h => ?_⟩
    rw [eZ, val]; exact mul_pos (t0 c) (p c c' h)
  choose ρ ζ σ hR using fun c => rat_pt (eventually_eventually_nhds.2 (good_open (g0 c)))
  -- numbers of the pins
  let ν : C × Fin (r + 4) → ℕ := fun j => (Fintype.equivFin (C × Fin (r + 4)) j).val
  have νi : Function.Injective ν := Fin.val_injective.comp (Fintype.equivFin _).injective
  obtain ⟨ε, ε0, h1, h2⟩ : ∃ q : ℚ, (0 : ℝ) < q ∧ (∀ j : C × Fin (r + 4), Good (w1f a lm) j.1 ((ρ j.1 : ℝ) + ν j * q, (ζ j.1 : ℝ) + (if (j.2 : ℕ) = 3 then (q : ℝ) else 0), fun l => (σ j.1 l : ℝ) + if (j.2 : ℕ) = l + 4 then (q : ℝ) else 0)) ∧
      ∀ j j' : C × Fin (r + 4), ρ j.1 ≠ ρ j'.1 → (ρ j.1 : ℝ) + ν j * q ≠ ρ j'.1 + ν j' * q := by
    refine PT4.Fb.rat_ev (p := fun q => (∀ j : C × Fin (r + 4), Good (w1f a lm) j.1 ((ρ j.1 : ℝ) + ν j * q, (ζ j.1 : ℝ) + (if (j.2 : ℕ) = 3 then q else 0), fun l => (σ j.1 l : ℝ) + if (j.2 : ℕ) = l + 4 then q else 0)) ∧
      ∀ j j' : C × Fin (r + 4), ρ j.1 ≠ ρ j'.1 → (ρ j.1 : ℝ) + ν j * q ≠ ρ j'.1 + ν j' * q) (nhdsWithin_le_nhds ((eventually_all.2 fun j => ?_).and (eventually_all.2 fun j => eventually_all.2 fun j' => ?_)))
    · have ci : ∀ P : Prop, [Decidable P] → Continuous fun q : ℝ => if P then q else 0 := fun P _ => by by_cases k : P <;> simp only [k, ite_true, ite_false] <;> fun_prop
      have cc : Continuous fun q : ℝ => (((ρ j.1 : ℝ) + ν j * q, (ζ j.1 : ℝ) + (if (j.2 : ℕ) = 3 then q else 0), fun l => (σ j.1 l : ℝ) + if (j.2 : ℕ) = l + 4 then q else 0) : ℝ × ℝ × (Fin r → ℝ)) :=
        (by fun_prop : Continuous fun q : ℝ => (ρ j.1 : ℝ) + ν j * q).prodMk ((continuous_const.add (ci _)).prodMk (continuous_pi fun l => continuous_const.add (ci _)))
      have e0 : (((ρ j.1 : ℝ) + ν j * 0, (ζ j.1 : ℝ) + (if (j.2 : ℕ) = 3 then (0 : ℝ) else 0), fun l => (σ j.1 l : ℝ) + if (j.2 : ℕ) = l + 4 then (0 : ℝ) else 0) : ℝ × ℝ × (Fin r → ℝ)) = ((ρ j.1 : ℝ), (ζ j.1 : ℝ), fun l => (σ j.1 l : ℝ)) := by simp
      have := hR j.1
      rw [← e0] at this
      exact (cc.tendsto 0).eventually this
    · by_cases k : ρ j.1 = ρ j'.1
      · exact Eventually.of_forall fun _ h => absurd k h
      · have c1 : Continuous fun q : ℝ => (ρ j.1 : ℝ) + ν j * q := by fun_prop
        have c2 : Continuous fun q : ℝ => (ρ j'.1 : ℝ) + ν j' * q := by fun_prop
        have ne : (ρ j.1 : ℝ) + ν j * 0 - (ρ j'.1 + ν j' * 0) ≠ 0 := by rw [mul_zero, mul_zero, add_zero, add_zero, sub_ne_zero]; exact_mod_cast k
        exact (((c1.sub c2).tendsto 0).eventually_ne ne).mono fun _ h _ => sub_ne_zero.1 h
  have ε1 : (0 : ℚ) < ε := by exact_mod_cast ε0
  let x : C × Fin (r + 4) → ℚ := fun j => ρ j.1 + ν j * ε
  have xi : Function.Injective x := fun j j' e => by
    have e : ρ j.1 + ν j * ε = ρ j'.1 + ν j' * ε := e
    by_cases k : ρ j.1 = ρ j'.1
    · rw [k] at e
      have : (ν j : ℚ) = ν j' := mul_right_cancel₀ ε1.ne' (add_left_cancel e)
      exact νi (by exact_mod_cast this)
    · exact absurd (by exact_mod_cast e) (h2 j j' k)
  refine ⟨lm, l0, x, fun j => ζ j.1 + if (j.2 : ℕ) = 3 then ε else 0, fun j l => σ j.1 l + if (j.2 : ℕ) = l + 4 then ε else 0, xi, fun c w hw hj => ?_, fun c i => ?_⟩
  · refine pins_gen w hw (ρ := ρ c) (ζ := ζ c) (σ := fun l => σ c l) ε0.ne' (x := fun i => (x (c, i) : ℝ)) (fun i i' e => ?_) fun i => ?_
    · have e : (x (c, i) : ℝ) = x (c, i') := e
      exact (Prod.mk.inj (xi (by exact_mod_cast e))).2
    · have := hj i
      push_cast [apply_ite (Rat.cast : ℚ → ℝ)] at this
      exact this
  · have := h1 (c, i)
    simp only [x]
    push_cast [apply_ite (Rat.cast : ℚ → ℝ)]
    exact this

end

end PT4.Dm.W
