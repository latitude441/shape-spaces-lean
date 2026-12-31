/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetAllDim.Def
public import Library.FacetEveryDimension.BaseDefs
public import Library.FacetEveryDimension.Defs
public import Library.FacetEveryDimension.Facts
public import Library.FacetEveryDimension.Frame
public import Library.FacetEveryDimension.Open
public import Library.FacetEveryDimension.Parabola
public import Library.FacetEveryDimension.Rays
public import Library.FacetEveryDimension.WinDefs
public import Library.FacetFamilyDim.Cap
public import Library.FacetFamilyDim.Cone
public import Library.FacetFamilyDim.Facts
public import Library.FacetFamilyDim.Parabola
public import Library.FacetFamilyDim.Win
public import Library.FacetFamilyDim.WinDefs
public import Library.FacetFamilyEveryType.StepDefs
public import Library.FacetGeneric.Pins
public import Library.LargeHosts.Frame
public import Library.NamelessSpaces.StrongWindow

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
(1) `pins12`: the pins of a vertex of the star are points of a parabola at integer places. Choose rational places in general position near the given real data (a dense choice; each condition on the pins is open), and multiply all of them by a common multiple. A multiple of 12 of the denominators is also a common multiple, so all places are divisible by 12.
(2) `winFacts12`: the numbers of the window for a star, with these places. The proof is the one for places divisible by 6, with 12 for 6.
(3) `parP`: the numbers of the window for the large layout. Take the numbers A₀ of a window of half width H'. Keep the steep caps, and take the half width H = H' + 20r + 20 with the centres of the linking caps at H' + 10j, 1 ≤ j ≤ 2r. The conditions on the half width are lower bounds. The conditions on the centres are distances: two centres have distance at least 10, and each has distance at least 10 from the box of half width H'.

Notes on the statements. No cited theorem. Because the steep caps are those of A₀, an upper cap of the first sort is ≤ 0 only over the box of half width H'.

=== STATEMENTS
* pins12, winFacts12 : the pins of a star, with places that are divisible by 12.
* parP : the numbers of the window in a box of half width H = H' + 20r + 20, with the linking caps at the centres H' + 10j.
-/

/-! # Hosts of every large size: the window -/

open Module Matrix Filter Topology

namespace PT4.Fdm.W.Big
open PT4.Dm PT4.Dm.W PT4.Fdm.W
open PT4.Dim (F5 FF Ix)
open PT4.Fm (IsRat)

variable {r : ℕ}

section
variable {C : Type} [Fintype C] {a δ : C → Fin 4 ⊕ Fin r → ℝ}

/-- PINS WITH INTEGER PLACES, the columns divisible by 12 -/
theorem pins12 (h1 : ∀ c, 0 < a c (.inl 1)) (h3 : ∀ c, 0 < a c (.inl 3)) (z : ∀ c, ∑ k, a c k * δ c k = 0) (p : ∀ c c', c' ≠ c → 0 < ∑ k, a c' k * δ c k) (hx : ∀ c, δ c (.inl 0) ≠ 0) :
    ∃ (κ : Fin 4 ⊕ Fin r → ℝ) (R : ℝ) (d : Pd r (C × Fin (r + 4))) (w : C → FF r), (∀ k, 0 < κ k ∧ κ k ∈ RA) ∧ (1 < R ∧ R ∈ RA) ∧ (Pins d (Prod.fst : C × Fin (r + 4) → C) ∧ (∀ j l, IsRat (d.s j l)) ∧ ∀ j, 12 ∣ d.u j) ∧ (∀ c, w c = wf (Qs r R) (fun k => a c k / κ k) 0) ∧
      (∀ c, 0 < (w c).1 2 ∧ 0 < (w c).1 4) ∧ ∀ j, (d.v j : ℝ) ^ 2 < d.hgt j (w j.1) ∧ ∀ c, c ≠ j.1 → 0 < d.pin j (d.hgt j (w j.1)) (w c) := by
  obtain ⟨lm, l0, x, y, s, xi, gen, hg⟩ := rays1 h3 z p hx
  obtain ⟨N0, n0, hN⟩ := comden (Sum.elim x y)
  choose mx hmx using fun j => hN (.inl j)
  choose mz hmz using fun j => hN (.inr j)
  simp only [Sum.elim_inl, Sum.elim_inr] at hmx hmz
  obtain ⟨N, hNe⟩ : ∃ N : ℝ, N = 12 * N0 := ⟨_, rfl⟩
  have n1 : (1 : ℝ) ≤ N0 := by exact_mod_cast n0
  have N1 : 1 < N := by rw [hNe]; linarith
  have Np : 0 < N := by linarith
  let d : Pd r (C × Fin (r + 4)) := ⟨fun j => 12 * mx j, fun j => 12 * mz j, fun j l => (s j l : ℝ)⟩
  have eu : ∀ j, (d.u j : ℝ) = N * x j := fun j => by
    have : (N0 : ℝ) * x j = mx j := by exact_mod_cast hmx j
    show ((12 * mx j : ℤ) : ℝ) = _
    push_cast; rw [hNe, ← this]; ring
  have ev : ∀ j, (d.v j : ℝ) = N * y j := fun j => by
    have : (N0 : ℝ) * y j = mz j := by exact_mod_cast hmz j
    show ((12 * mz j : ℤ) : ℝ) = _
    push_cast; rw [hNe, ← this]; ring
  let κ : Fin 4 ⊕ Fin r → ℝ := Sum.elim ![N, N ^ 2, lm * N, lm * N ^ 2] fun _ => lm
  have κ0 : ∀ k, 0 < κ k := by
    rintro (k | l)
    · fin_cases k
      exacts [Np, pow_pos Np 2, mul_pos l0 Np, mul_pos l0 (pow_pos Np 2)]
    · exact l0
  have NA : N ∈ RA := by rw [hNe]; have := ra_rat (12 * N0 : ℚ); push_cast at this; exact this
  have κA : ∀ k, κ k ∈ RA := by
    rintro (k | l)
    · fin_cases k
      exacts [NA, pow_mem NA 2, mul_mem (ra_rat _) NA, mul_mem (ra_rat _) (pow_mem NA 2)]
    · exact ra_rat _
  let w : C → FF r := fun c => wf (Qs r (N ^ 2)) (fun k => a c k / κ k) 0
  have w2 : ∀ c, 0 < (w c).1 2 := fun c => by
    have : (w c).1 2 = a c (.inl 1) / κ (.inl 1) := co_wf _ _ 0 (.inl 1)
    rw [this]; exact div_pos (h1 c) (κ0 _)
  have w4 : ∀ c, 0 < (w c).1 4 := fun c => by
    have : (w c).1 4 = a c (.inl 3) / κ (.inl 3) := co_wf _ _ 0 (.inl 3)
    rw [this]; exact div_pos (h3 c) (κ0 _)
  -- the scaling
  have sc : ∀ j Z c, d.pin j (N ^ 2 * Z) (w c) = pnt ((x j : ℝ), (x j : ℝ) ^ 2) ((y j : ℝ), Z) (d.s j) (w1f a lm c) := fun j Z c => by
    rw [Pd.pin, eu, ev, wf_val, w1f, wf_val]
    show N * x j * (a c (.inl 0) / N) + ((N * x j) ^ 2 - N ^ 2) * (a c (.inl 1) / N ^ 2) + N * y j * (a c (.inl 2) / (lm * N)) + (N ^ 2 * Z - N ^ 2) * (a c (.inl 3) / (lm * N ^ 2)) + ∑ l, (d.s j l - 1 / 2) * (a c (.inr l) / lm) =
      x j * (a c (.inl 0) / 1) + ((x j : ℝ) ^ 2 - 1) * (a c (.inl 1) / 1) + y j * (a c (.inl 2) / lm) + (Z - 1) * (a c (.inl 3) / lm) + ∑ l, (d.s j l - 1 / 2) * (a c (.inr l) / lm)
    have := Np.ne'; have := l0.ne'
    congr 1
    field_simp
  have w14 : ∀ c, 0 < (w1f a lm c).1 4 := fun c => by
    have : (w1f a lm c).1 4 = a c (.inl 3) / lm := co_wf (Qs r 1) _ 0 (.inl 3)
    rw [this]; exact div_pos (h3 c) l0
  have hh : ∀ j, d.hgt j (w j.1) = N ^ 2 * Zf (w1f a lm j.1) ((x j : ℝ), (y j : ℝ), d.s j) := fun j => by
    rw [hgt_iff d j (w4 _), sc]
    exact (Zf_iff (w14 j.1) ((x j : ℝ), (y j : ℝ), d.s j) _).1 rfl
  refine ⟨κ, N ^ 2, d, w, fun k => ⟨κ0 k, κA k⟩, ⟨by nlinarith, pow_mem NA 2⟩, ⟨?_, fun j l => ⟨s j l, rfl⟩, fun j => ⟨mx j, rfl⟩⟩, fun c => rfl, fun c => ⟨w2 c, w4 c⟩, fun j => ⟨?_, fun c hc => ?_⟩⟩
  · refine ⟨fun j j' ne => ?_, fun j => (hg j.1 j.2).2.1, fun j l => isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (s j l), fun c => ⟨(c, ⟨0, by omega⟩), rfl⟩, fun c w0 h4 hj => ?_⟩
    · have : mx j ≠ mx j' := fun e => ne (xi (by
        have h := hmx j
        rw [e, ← hmx j'] at h
        exact mul_left_cancel₀ (by exact_mod_cast n0.ne') h))
      have := Int.one_le_abs (sub_ne_zero.2 this)
      show 3 ≤ |12 * mx j - 12 * mx j'|
      rw [← mul_sub, abs_mul]; norm_num; omega
    · have k := gen c (![w0.1 0, N * w0.1 1, N ^ 2 * w0.1 2, N * w0.1 3, 0], w0.2) rfl fun i => by
        have := hj (c, i) rfl
        rw [Pd.pin, eu, ev, pnt_all] at this
        rw [pnt_all]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have e : ∑ l, d.s (c, i) l * w0.2 l = ∑ l, (s (c, i) l : ℝ) * w0.2 l := rfl
        rw [e] at this
        linear_combination this
      have k1 := congrArg Prod.fst k
      have k2 : w0.2 = 0 := congrArg Prod.snd k
      have e0 : w0.1 0 = 0 := congrFun k1 0
      have e1 : N * w0.1 1 = 0 := congrFun k1 1
      have e2 : N ^ 2 * w0.1 2 = 0 := congrFun k1 2
      have e3 : N * w0.1 3 = 0 := congrFun k1 3
      refine Prod.ext (funext fun i => ?_) k2
      fin_cases i
      exacts [e0, (mul_eq_zero.1 e1).resolve_left Np.ne', (mul_eq_zero.1 e2).resolve_left (pow_ne_zero 2 Np.ne'), (mul_eq_zero.1 e3).resolve_left Np.ne', h4]
  · rw [hh, ev, mul_pow]
    exact mul_lt_mul_of_pos_left (hg j.1 j.2).1 (pow_pos Np 2)
  · rw [hh, sc]; exact (hg j.1 j.2).2.2 c hc

end

/-- the pins of a star with places divisible by 12 (the facts `winFactsR` with 12 for 6 in the common multiple).
HAND PROOF. As for `winFactsR`: choose the pins with rational coordinates in general position and multiply by a common multiple; a multiple of 12 is also a common multiple.
FIDELITY. The columns u_j of the window are divisible by 12, as the printed layout asks (places 3 mod 12 for the columns k₀ + u_j with k₀ = 3 mod 12). -/
theorem winFacts12 (r : ℕ) (I V : Type) [Fintype I] [Fintype V] (h0 : EV (r + 5)) (P0 : I → EV (r + 5)) (y : V → EV (r + 5)) (inc : V → I → Prop) (hS : Star h0 P0) (hV : Verts h0 P0 y inc) (hI : Inc inc) :
    ∃ (J : Type) (_ : Fintype J) (θ : FF r ≃ₗ[ℝ] EV (r + 5)) (d : Pd r J) (q : J → V ⊕ I) (W Δ : ℕ) (G : I → EV (r + 5)),
      ((∀ j l, IsRat (d.s j l)) ∧ ∀ j, 12 ∣ d.u j) ∧ Pins d q ∧ 1 ≤ W ∧ InnP W (-pf θ h0) ∧ OC θ h0 d q W Δ y P0 G := by
  classical
  obtain ⟨u0, Γ, D, b, a, ⟨au, aΓ, ab'⟩, ⟨u1, u2⟩, ⟨g1, g2, g3, g4⟩, ⟨b1, b2, b3, b4⟩, d1, d2, d3⟩ := coneFrameR r I V h0 P0 y inc hS hV hI (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
  have dot : ∀ c c', ∑ k, a c' k * (D c ⬝ᵥ b k) = D c ⬝ᵥ Sum.elim y Γ c' := fun c c' => by rw [b3, dotProduct_sum]; exact Finset.sum_congr rfl fun k _ => by rw [dotProduct_smul, smul_eq_mul]
  obtain ⟨κ, R, d, w, hκ, ⟨R1, RA'⟩, ⟨Pn, Pq⟩, hw, w24, pj⟩ := pins12 (a := a) (δ := fun c k => D c ⬝ᵥ b k) (fun c => (b4 c).1) (fun c => (b4 c).2) (fun c => by rw [dot]; exact d1 c) (fun c c' h => by rw [dot]; exact d2 c c' h) d3
  let β : Fin 4 ⊕ Fin r → EV (r + 5) := fun k => κ k • b k
  have hβ : ∀ k, h0 ⬝ᵥ β k = 0 := fun k => by show h0 ⬝ᵥ (κ k • b k) = 0; rw [dotProduct_smul, b1, smul_zero]
  have li : LinearIndependent ℝ β := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have := Fintype.linearIndependent_iff.1 b2 (fun k => c k * κ k) (by rw [← hc]; exact Finset.sum_congr rfl fun k _ => by rw [mul_smul]) k
    exact (mul_eq_zero.1 this).resolve_right (hκ k).1.ne'
  have Tb : ∀ c, Sum.elim y Γ c = ∑ k, (a c k / κ k) • β k := fun c => by
    rw [b3]; exact Finset.sum_congr rfl fun k _ => by show _ = _ • (κ k • b k); rw [smul_smul, div_mul_cancel₀ _ (hκ k).1.ne']
  -- the numbers of the further vectors
  let kc : V ⊕ I → ℝ := Sum.elim (fun _ => 0) fun e => -(P0 e ⬝ᵥ Γ e) / (P0 e ⬝ᵥ u0)
  have ke : ∀ e, 0 < kc (.inr e) := fun e => div_pos (neg_pos.2 (g2 e)) (u2 e)
  let g : ℝ → V ⊕ I → FF r := fun τ c => w c + (τ * kc c) • (PT4.Dim.one, 0)
  have g4' : ∀ τ c, (g τ c).1 4 = (w c).1 4 := fun τ c => by show (w c).1 4 + (τ * kc c) * PT4.Dim.one 4 = _; simp [PT4.Dim.one]
  have g2' : ∀ τ c, (g τ c).1 2 = (w c).1 2 := fun τ c => by show (w c).1 2 + (τ * kc c) * PT4.Dim.one 2 = _; simp [PT4.Dim.one]
  have gp : ∀ τ j Z c, d.pin j Z (g τ c) = d.pin j Z (w c) + τ * kc c := fun τ j Z c => by
    show d.pin j Z (w c + _) = _
    rw [map_add, map_smul, Pd.pin, pnt_o, smul_eq_mul, mul_one]
  have gh : ∀ τ j c, d.hgt j (g τ c) = d.hgt j (w c) - τ * kc c / (w c).1 4 := fun τ j c => by
    unfold Pd.hgt; rw [gp, g4']; ring
  let ρ : I → Fin 4 ⊕ Fin r → ℝ := fun e k => P0 e ⬝ᵥ β k / (P0 e ⬝ᵥ u0)
  obtain ⟨τ, τ0, H1, H2, H3⟩ : ∃ τ : ℚ, (0 : ℝ) < τ ∧ (∀ j : (V ⊕ I) × Fin (r + 4), 0 < d.hgt j (g τ j.1) - (d.v j : ℝ) ^ 2) ∧ (∀ (j : (V ⊕ I) × Fin (r + 4)) c, c ≠ j.1 → 0 < d.pin j (d.hgt j (g τ j.1)) (g τ c)) ∧
      ∀ e, ((τ : ℝ) * ρ e (.inl 0)) ^ 2 + 1 < R + τ * ρ e (.inl 1) ∧ ((τ : ℝ) * ρ e (.inl 2)) ^ 2 + 1 < R + τ * ρ e (.inl 3) ∧ ∀ l, 0 < 1 / 2 + (τ : ℝ) * ρ e (.inr l) ∧ 1 / 2 + (τ : ℝ) * ρ e (.inr l) < 1 := by
    refine PT4.Fb.rat_ev (p := fun τ => (∀ j : (V ⊕ I) × Fin (r + 4), 0 < d.hgt j (g τ j.1) - (d.v j : ℝ) ^ 2) ∧ (∀ (j : (V ⊕ I) × Fin (r + 4)) c, c ≠ j.1 → 0 < d.pin j (d.hgt j (g τ j.1)) (g τ c)) ∧
      ∀ e, (τ * ρ e (.inl 0)) ^ 2 + 1 < R + τ * ρ e (.inl 1) ∧ (τ * ρ e (.inl 2)) ^ 2 + 1 < R + τ * ρ e (.inl 3) ∧ ∀ l, 0 < 1 / 2 + τ * ρ e (.inr l) ∧ 1 / 2 + τ * ρ e (.inr l) < 1)
      (nhdsWithin_le_nhds ((eventually_all.2 fun j => ?_).and ((eventually_all.2 fun j => eventually_all.2 fun c => ?_).and (eventually_all.2 fun e => ?_))))
    · simp only [gh]
      have c1 : Continuous fun τ : ℝ => d.hgt j (w j.1) - τ * kc j.1 / (w j.1).1 4 - (d.v j : ℝ) ^ 2 := by fun_prop
      exact (c1.tendsto 0).eventually_const_lt (by have := (pj j).1; simp; linarith)
    · by_cases k : c = j.1
      · exact Eventually.of_forall fun _ h => absurd k h
      · have e : ∀ τ, d.pin j (d.hgt j (g τ j.1)) (g τ c) = d.pin j 0 (w c) + (d.hgt j (w j.1) - τ * kc j.1 / (w j.1).1 4) * (w c).1 4 + τ * kc c := fun τ => by rw [gp, gh, pin_Z]
        simp only [e]
        have c1 : Continuous fun τ : ℝ => d.pin j 0 (w c) + (d.hgt j (w j.1) - τ * kc j.1 / (w j.1).1 4) * (w c).1 4 + τ * kc c := by fun_prop
        refine ((c1.tendsto 0).eventually_const_lt ?_).mono fun _ h _ => h
        have := (pj j).2 c k
        rw [pin_Z] at this
        simpa using this
    · have c0 : Continuous fun τ : ℝ => (τ * ρ e (.inl 0)) ^ 2 + 1 := by fun_prop
      have c1 : Continuous fun τ : ℝ => R + τ * ρ e (.inl 1) := by fun_prop
      have c2 : Continuous fun τ : ℝ => (τ * ρ e (.inl 2)) ^ 2 + 1 := by fun_prop
      have c3 : Continuous fun τ : ℝ => R + τ * ρ e (.inl 3) := by fun_prop
      refine ((c0.tendsto 0).eventually_lt (c1.tendsto 0) (by simpa using R1)).and (((c2.tendsto 0).eventually_lt (c3.tendsto 0) (by simpa using R1)).and (eventually_all.2 fun l => ?_))
      have c4 : Continuous fun τ : ℝ => 1 / 2 + τ * ρ e (.inr l) := by fun_prop
      exact ((c4.tendsto 0).eventually_const_lt (by simp)).and ((c4.tendsto 0).eventually_lt_const (by norm_num))
  -- the frame
  let U : EV (r + 5) := (τ : ℝ)⁻¹ • u0
  have Uu : ∀ n : EV (r + 5), n ⬝ᵥ U = (τ : ℝ)⁻¹ * n ⬝ᵥ u0 := fun n => by show n ⬝ᵥ (_ • _) = _; rw [dotProduct_smul, smul_eq_mul]
  have τi : (0 : ℝ) < (τ : ℝ)⁻¹ := inv_pos.2 τ0
  have hU : h0 ⬝ᵥ U < 0 := by rw [Uu]; exact mul_neg_of_pos_of_neg τi u1
  have PU : ∀ e, 0 < P0 e ⬝ᵥ U := fun e => by rw [Uu]; exact mul_pos τi (u2 e)
  obtain ⟨θ, hθ⟩ := frame (Qs_one (r := r) R) hU.ne hβ li
  have θ1 : θ (PT4.Dim.one, 0) = U := by rw [hθ, Qs_one, one_smul, Finset.sum_eq_zero fun k _ => by rw [co_one, zero_smul], add_zero]
  have geoE : ∀ e, geo θ (P0 e) (Γ e) = (τ * kc (.inr e)) • U + Γ e := fun e => by
    unfold geo
    rw [θ1]
    have : P0 e ⬝ᵥ Γ e / P0 e ⬝ᵥ U = -(τ * kc (.inr e)) := by
      show _ = -((τ : ℝ) * (-(P0 e ⬝ᵥ Γ e) / (P0 e ⬝ᵥ u0)))
      rw [Uu]; have := τ0.ne'; have := (u2 e).ne'; field_simp
    rw [this, neg_smul, sub_neg_eq_add]; exact add_comm _ _
  have cfE : ∀ c, cf θ y P0 Γ c = g τ c := fun c => by
    have e : cfg θ y P0 Γ c = (τ * kc c) • U + ∑ k, (a c k / κ k) • β k := by
      rw [← Tb]
      rcases c with f | e
      · show y f = ((τ : ℝ) * 0) • U + y f; rw [mul_zero, zero_smul, zero_add]
      · exact geoE e
    show θ.symm _ = w c + _
    rw [e, frame_wf (Qs_one R) hθ, wf_t, hw]
  have cfE' : cf θ y P0 Γ = g τ := funext cfE
  have lf : ∀ e, lift θ h0 (geo θ (P0 e) (Γ e)) = τ * kc (.inr e) := fun e => by
    unfold lift; rw [θ1, geoE, dotProduct_add, dotProduct_smul, g1, add_zero, smul_eq_mul, mul_div_cancel_right₀ _ hU.ne]
  have abE : ∀ e e', ab θ h0 (P0 e) (geo θ (P0 e') (Γ e')) = P0 e ⬝ᵥ Γ e' := fun e e' => by
    unfold ab; rw [lf, θ1, geoE, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
  -- the large numbers
  obtain ⟨W, W1, WR, We, Wb⟩ : ∃ W : ℕ, (1 : ℝ) < W ∧ R < W ∧ (∀ e, R + τ * ρ e (.inl 1) < W ∧ R + τ * ρ e (.inl 3) < W) ∧
      ∀ c, (|(g τ c).1 0| + |(g τ c).1 1| + |(g τ c).1 3| + ∑ j, |(g τ c).2 j|) / (w c).1 2 < W ∧ (|(g τ c).1 0| + |(g τ c).1 1| + |(g τ c).1 3| + ∑ j, |(g τ c).2 j|) / (w c).1 4 < W :=
    ((nat_big 1).and ((nat_big R).and ((eventually_all.2 fun e => (nat_big _).and (nat_big _)).and (eventually_all.2 fun c => (nat_big _).and (nat_big _))))).exists
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℕ, ∀ j : (V ⊕ I) × Fin (r + 4), d.hgt j (g τ j.1) - (d.v j : ℝ) ^ 2 < Δ := (eventually_all.2 fun j => nat_big _).exists
  have Wsq : (W : ℝ) < (W : ℝ) ^ 2 := by nlinarith
  refine ⟨(V ⊕ I) × Fin (r + 4), inferInstance, θ, d, Prod.fst, W, Δ, Γ, Pq, Pn, by exact_mod_cast W1.le, ?_, ?_⟩
  · have e : -pf θ h0 = pf θ (-h0) := LinearMap.ext fun w => by show -(h0 ⬝ᵥ θ w) = (-h0) ⬝ᵥ θ w; rw [neg_dotProduct]
    have k := pf_frame hθ (-h0) (-(h0 ⬝ᵥ U)) (neg_pos.2 hU).ne' (fun _ => 0) (neg_dotProduct _ _) fun k => by rw [neg_dotProduct, hβ]; simp
    have o : pf θ (-h0) (PT4.Dim.one, 0) = -(h0 ⬝ᵥ U) := by show (-h0) ⬝ᵥ θ _ = _; rw [θ1, neg_dotProduct]
    rw [e]
    refine ⟨by rw [o]; exact neg_pos.2 hU, _, _, _, by rw [o]; exact k, ?_, ?_, ?_, ?_, fun l => ?_⟩
    · simpa using R1
    · simpa using R1
    · show R + 0 < _; linarith
    · show R + 0 < _; linarith
    · norm_num
  · refine ⟨fun c => ?_, fun j => ?_, fun j c hc => ?_, fun e => ?_, fun e => ?_, fun e e' h => ?_, fun e e' h => ?_⟩
    · rw [cfE]
      refine ⟨by rw [g2']; exact (w24 c).1, by rw [g4']; exact (w24 c).2, ?_, ?_⟩
      · rw [g2']; exact (div_lt_iff₀ (w24 c).1).1 (Wb c).1
      · rw [g4']; exact (div_lt_iff₀ (w24 c).2).1 (Wb c).2
    · rw [cfE']; exact ⟨H1 j, hΔ j⟩
    · rw [cfE']; exact H2 j c hc
    · have k := pf_frame hθ (P0 e) (P0 e ⬝ᵥ U) (PU e).ne' (fun k => τ * ρ e k) rfl fun k => by
        show _ = P0 e ⬝ᵥ U * (τ * (P0 e ⬝ᵥ β k / (P0 e ⬝ᵥ u0)))
        rw [Uu]; have := τ0.ne'; have := (u2 e).ne'; field_simp
      have o : pf θ (P0 e) (PT4.Dim.one, 0) = P0 e ⬝ᵥ U := by show P0 e ⬝ᵥ θ _ = _; rw [θ1]
      obtain ⟨h1, h2, h3⟩ := H3 e
      exact ⟨by rw [o]; exact PU e, _, _, _, by rw [o]; exact k, h1, h2, (We e).1.trans Wsq, (We e).2.trans Wsq, h3⟩
    · rw [lf]; exact mul_pos τ0 (ke e)
    · rw [abE]; exact g3 e e' h
    · rw [abE, abE, abE, abE]; exact g4 e e' h

/-- THE NUMBERS OF THE WINDOW: besides the numbers `A0` there are the same steep caps in a box of half width H = H' + 20 r + 20, H' = the half width for `A0`, with linking caps at the centres H' + 10 j.
HAND PROOF. The conditions of `Par` on the half width and on the centres are lower bounds and distances; A₀ is a choice for the steep caps, and the centres H' + 10 j have distance ≥ 10 from each other and from the box of half width H'.
FIDELITY. `A.ka`, `A.ρ` (the steep caps) are those of `A0`, so the upper caps of the first sort can be ≤ 0 only over the box of half width H' = `A0.hh`. -/
theorem parP (r : ℕ) (J : Type) [Fintype J] (d : Pd r J) (sep : ∀ j j', j ≠ j' → 3 ≤ |d.u j - d.u j'|) (s01 : ∀ j i, 0 < d.s j i ∧ d.s j i < 1) (W Δ : ℕ) (hW : 1 ≤ W) :
    ∃ (nb0 nb B : ℕ) (A0 : Dat r J nb0) (A : Dat r J nb), Par d A0 W Δ B ∧ Par d A W Δ B ∧ A.ka = A0.ka ∧ A.ρ = A0.ρ ∧ A.hh = A0.hh + 20 * r + 20 ∧ ∀ p, A.M p = A0.hh + 10 * jn p := by
  classical
  obtain ⟨nb0, B, A0, P⟩ := parEx r J d sep s01 W Δ hW
  let M : Fin r × Bool → ℤ := fun p => A0.hh + 10 * jn p
  let hh : ℕ := A0.hh + 20 * r + 20
  let X := Fin (2 * hh + 1) ⊕ (J × Fin (r + 2) × Fin 6)
  have hE : (Δ : ℝ) + 1 ≤ (Δ : ℝ) + W + B + 1 := by
    have : (0 : ℝ) ≤ W := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    linarith
  obtain ⟨e, he⟩ : ∃ e : Fin (Fintype.card X) ≃ X, ∀ D : J → ℝ, Hts Δ D → StrictMono fun t => cval d (⟨A0.ka, A0.ρ, M, hh, e⟩ : Dat r J (Fintype.card X)) D (e t) := by
    by_cases ex : ∃ D : J → ℝ, Hts Δ D
    · obtain ⟨D0, h0⟩ := ex
      let e0 : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
      let A1 : Dat r J (Fintype.card X) := ⟨A0.ka, A0.ρ, M, hh, e0⟩
      have or := cval_or (d := d) (A := A1) (Δ := Δ) (fun i => P.sz i) hE sep s01
      obtain ⟨e, he⟩ := enum (fun x : X => cval d A1 D0 x) fun a b h => by
        by_contra ne
        rcases or a b ne with l | l
        · exact (l D0 h0).ne h
        · exact (l D0 h0).ne' h
      refine ⟨e, fun D hD a b hab => ?_⟩
      have l0 : cval d A1 D0 (e a) < cval d A1 D0 (e b) := he hab
      rcases or (e a) (e b) (fun h => hab.ne (e.injective h)) with l | l
      · have := l D hD
        rw [cval_e e0 e, cval_e e0 e] at this
        exact this
      · exact absurd (l D0 h0) l0.not_gt
    · exact ⟨(Fintype.equivFin X).symm, fun D hD => absurd ⟨D, hD⟩ ex⟩
  have h1 := P.hh1
  refine ⟨nb0, _, B, A0, ⟨A0.ka, A0.ρ, M, hh, e⟩, P, ⟨P.W1, P.bu, P.bv, P.hρ, P.hka, fun p => ?_, fun p p' h => ?_, by show 10 * A0.ka ≤ A0.hh + 20 * r + 20; omega, fun p => ?_, he⟩, rfl, rfl, rfl, fun p => rfl⟩
  · show (A0.ka : ℤ) ≤ A0.hh + 10 * jn p; omega
  · have : jn p ≠ jn p' := fun k => h (jn_inj k)
    show 5 ≤ |((A0.hh : ℤ) + 10 * jn p) - (A0.hh + 10 * jn p')|
    rw [le_abs]; omega
  · have := (jn_bd p).2
    show (A0.hh : ℤ) + 10 * jn p + 10 ≤ (A0.hh + 20 * r + 20 : ℕ); push_cast; omega

end PT4.Fdm.W.Big
