/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyEveryType.Windef
public import Library.FacetFamilyEveryType.StepDefs
public import Library.FacetEveryType.Pins

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
RATIONAL PINS. `pinsFourR`: for each 3-polytope there are a scale l and pins with rational K, u, z that are good for the scaled vertices, for the rational window.
Let u, z, gap be the pins of `pinsFour`. The conditions `lo`, `hi`, `Good4` and z(j3) /= z(j0) are strict, so they hold for all u', z' with |u'-u|, |z'-z| < d for some d > 0, and d <= gap/8. (`rat_z`) x -> a rational number near x, of size <= 1/20, 0 for x = 0; it is one function of the value x, so equal z stay equal. (`rat_u`) If |u^2 - 1| <= c, c > 0, u /= 0, then u + t (sign u - u) has |v^2 - 1| < c for small t > 0; take a rational number near it. The columns keep the gap gap' in (gap/4, gap/2), so different pins stay different. K is any rational number >= 30/gap'.

Notes on the statements. The number l need not be rational: it goes into the frame, not into the window. No cited theorem.

=== STATEMENTS
* pinsFourR : For each 3-polytope there are a scale and RATIONAL pins, with a free pin between any two pins in use, for which it is good (`pinsFourR`).
-/

/-! # Facet family every type: pins

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Fm

open PT4.Pb (gm4 Good4)

theorem rat_z {x ε : ℝ} (h : |x| ≤ 1 / 20) (ε0 : 0 < ε) : ∃ r : ℚ, |(r : ℝ)| ≤ 1 / 20 ∧ |(r : ℝ) - x| < ε ∧ (x = 0 → r = 0) := by
  have h := abs_le.1 h
  rcases lt_trichotomy x 0 with k | k | k
  · obtain ⟨r, r1, r2⟩ := exists_rat_btwn (show x < min (x + ε) 0 from lt_min (by linarith) k)
    have a := min_le_left (x + ε) 0; have b := min_le_right (x + ε) 0
    exact ⟨r, abs_le.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩, fun e => absurd e k.ne⟩
  · exact ⟨0, by norm_num, by rw [k]; simpa using ε0, fun _ => rfl⟩
  · obtain ⟨r, r1, r2⟩ := exists_rat_btwn (show max (x - ε) 0 < x from max_lt (by linarith) k)
    have a := le_max_left (x - ε) 0; have b := le_max_right (x - ε) 0
    exact ⟨r, abs_le.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩, fun e => absurd e k.ne'⟩

theorem rat_u' {u c ε : ℝ} (u0 : 0 < u) (c0 : 0 < c) (h : |u ^ 2 - 1| ≤ c) (ε0 : 0 < ε) : ∃ r : ℚ, |(r : ℝ) ^ 2 - 1| ≤ c ∧ |(r : ℝ) - u| < ε := by
  have h := abs_le.1 h
  rcases lt_trichotomy u 1 with k | k | k
  · obtain ⟨r, r1, r2⟩ := exists_rat_btwn (show u < min (u + ε) 1 from lt_min (by linarith) k)
    have a := min_le_left (u + ε) 1; have b := min_le_right (u + ε) 1
    exact ⟨r, abs_le.2 ⟨by nlinarith, by nlinarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  · exact ⟨1, by norm_num; exact c0.le, by rw [k]; simpa using ε0⟩
  · obtain ⟨r, r1, r2⟩ := exists_rat_btwn (show max (u - ε) 1 < u from max_lt (by linarith) k)
    have a := le_max_left (u - ε) 1; have b := le_max_right (u - ε) 1
    exact ⟨r, abs_le.2 ⟨by nlinarith, by nlinarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩

theorem rat_u {u c ε : ℝ} (u0 : u ≠ 0) (c0 : 0 < c) (h : |u ^ 2 - 1| ≤ c) (ε0 : 0 < ε) : ∃ r : ℚ, |(r : ℝ) ^ 2 - 1| ≤ c ∧ |(r : ℝ) - u| < ε := by
  rcases lt_or_gt_of_ne u0 with k | k
  · obtain ⟨r, a, b⟩ := rat_u' (u := -u) (by linarith) c0 (by rw [neg_sq]; exact h) ε0
    refine ⟨-r, by push_cast; rw [neg_sq]; exact a, ?_⟩
    rw [← abs_neg]; push_cast
    rwa [show -(-(r : ℝ) - u) = r - -u by ring]
  · exact rat_u' k c0 h ε0

/-- PINS CAN BE MADE RATIONAL -/
theorem pins_rat {O : Type} [Finite O] {m : ℕ} {K γ : ℝ} {u z : Fin m → ℝ} {q : Fin m → Option O} {g : O → Fin 4 → ℝ} (P : PT4.Pb.Pn4 K γ u z q) (G : Good4 u z q g) :
    ∃ (K' γ' : ℝ) (u' z' : Fin m → ℝ), Pn4 K' γ' u' z' q ∧ Good4 u' z' q g ∧ IsRat K' ∧ (∀ j, IsRat (u' j)) ∧ ∀ j, IsRat (z' j) := by
  classical
  obtain ⟨jl, l1, l2⟩ := P.lo
  obtain ⟨jh, h1, h2⟩ := P.hi
  choose jf f1 f2 f3 f4 f5 f6 f7 using P.four
  have cu : ∀ j, Continuous fun x : (Fin m → ℝ) × (Fin m → ℝ) => x.1 j := fun j => by fun_prop
  have cz : ∀ j, Continuous fun x : (Fin m → ℝ) × (Fin m → ℝ) => x.2 j := fun j => by fun_prop
  have cg : ∀ o j, Continuous fun x : (Fin m → ℝ) × (Fin m → ℝ) => gm4 (g o) (x.1 j) (x.2 j) := fun o j => by unfold gm4; fun_prop
  have ev : ∀ᶠ x : (Fin m → ℝ) × (Fin m → ℝ) in 𝓝 (u, z), ((-1 < x.1 jl ∧ x.1 jl < 0) ∧ (0 < x.1 jh ∧ x.1 jh < 1)) ∧ (∀ o, x.2 (jf o 3) ≠ x.2 (jf o 0)) ∧
      ∀ j f, q j = some f → ∀ o, o ≠ f → 0 < gm4 (g o) (x.1 j) (x.2 j) - gm4 (g f) (x.1 j) (x.2 j) := by
    refine ((((cu jl).tendsto (u, z)).eventually ((lt_mem_nhds l1).and (gt_mem_nhds l2))).and (((cu jh).tendsto (u, z)).eventually ((lt_mem_nhds h1).and (gt_mem_nhds h2)))).and (Eventually.and (eventually_all.2 fun o => ?_) (eventually_all.2 fun j => eventually_all.2 fun f => ?_))
    · have := (((cz (jf o 3)).sub (cz (jf o 0))).tendsto (u, z)).eventually (isOpen_ne.mem_nhds (sub_ne_zero.2 (f7 o)))
      exact this.mono fun x hx => sub_ne_zero.1 hx
    · by_cases k : q j = some f
      · have : ∀ᶠ x : (Fin m → ℝ) × (Fin m → ℝ) in 𝓝 (u, z), ∀ o, o ≠ f → 0 < gm4 (g o) (x.1 j) (x.2 j) - gm4 (g f) (x.1 j) (x.2 j) := eventually_all.2 fun o => by
          by_cases k' : o = f
          · exact Eventually.of_forall fun x a => absurd k' a
          · exact ((((cg o j).sub (cg f j)).tendsto (u, z)).eventually (lt_mem_nhds (G.2 j f k o k'))).mono fun x a _ => a
        exact this.mono fun x a _ => a
      · exact Eventually.of_forall fun x a => absurd a k
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 ev
  have γ0 := P.γ0
  have ε0 : 0 < min δ (γ / 8) := lt_min δ0 (by linarith)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min δ (γ / 8) := ⟨_, rfl⟩
  rw [← hε] at ε0
  have εd : ε ≤ δ := hε ▸ min_le_left _ _
  have εg : ε ≤ γ / 8 := hε ▸ min_le_right _ _
  have Z : ∀ x : ℝ, ∃ r : ℚ, |x| ≤ 1 / 20 → |(r : ℝ)| ≤ 1 / 20 ∧ |(r : ℝ) - x| < ε ∧ (x = 0 → r = 0) := fun x => by
    by_cases k : |x| ≤ 1 / 20
    · obtain ⟨r, h⟩ := rat_z k ε0; exact ⟨r, fun _ => h⟩
    · exact ⟨0, fun h => absurd h k⟩
  choose rz hz using Z
  have une : ∀ j, u j ≠ 0 := fun j k => by
    have : |u j ^ 2 - 1| ≤ 1 / 4 := by
      rcases hq : q j with _ | f
      · exact (P.no j hq).1
      · exact (P.so j f hq).trans (by norm_num)
    rw [k] at this; norm_num [abs_le] at this
  have U : ∀ j, ∃ r : ℚ, |(r : ℝ) - u j| < ε ∧ (∀ f, q j = some f → |(r : ℝ) ^ 2 - 1| ≤ 1 / 8) ∧ (q j = none → |(r : ℝ) ^ 2 - 1| ≤ 1 / 4) := fun j => by
    rcases hq : q j with _ | f
    · obtain ⟨r, a, b⟩ := rat_u (une j) (by norm_num) (P.no j hq).1 ε0
      exact ⟨r, b, fun f h => (by cases h), fun _ => a⟩
    · obtain ⟨r, a, b⟩ := rat_u (une j) (by norm_num) (P.so j f hq) ε0
      exact ⟨r, b, fun f h => a, fun h => (by cases h)⟩
  choose ru u1 u2 u3 using U
  obtain ⟨d, d1, d2⟩ := exists_rat_btwn (show γ / 4 < γ / 2 by linarith)
  have d0 : (0 : ℝ) < d := by linarith
  have gap : ∀ i j, i < j → (ru i : ℝ) + d ≤ ru j := fun i j h => by
    have := P.gap i j h; have a := abs_lt.1 (u1 i); have b := abs_lt.1 (u1 j); linarith
  have inj : ∀ i j, u i ≠ u j → (ru i : ℝ) ≠ ru j := fun i j h e => by
    rcases lt_trichotomy i j with k | k | k
    · have := gap i j k; linarith
    · exact h (by rw [k])
    · have := gap j i k; linarith
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hδ (y := (fun j => (ru j : ℝ), fun j => (rz (z j) : ℝ))) (by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff δ0).2 fun j => (u1 j).trans_le εd, (dist_pi_lt_iff δ0).2 fun j => (hz _ (P.z1 j)).2.1.trans_le εd⟩)
  refine ⟨((30 / d : ℚ) : ℝ), d, fun j => ru j, fun j => rz (z j), ?_, ⟨G.1, a4⟩, ⟨_, rfl⟩, fun j => ⟨_, rfl⟩, fun j => ⟨_, rfl⟩⟩
  exact
    { γ0 := d0
      γ1 := by have := P.γ1; linarith
      K1 := by push_cast; rw [div_mul_cancel₀ _ d0.ne']
      gap := gap
      z1 := fun j => (hz _ (P.z1 j)).1
      so := fun j f h => u2 j f h
      no := fun j h => ⟨u3 j h, by have := (hz _ (P.z1 j)).2.2 (P.no j h).2; rw [this]; norm_num⟩
      four := fun o => ⟨jf o, f1 o, inj _ _ (f2 o), inj _ _ (f3 o), inj _ _ (f4 o), by simp only [f5 o], by simp only [f6 o], a3 o⟩
      lo := ⟨jl, a1⟩
      hi := ⟨jh, a2⟩
      sep := P.sep }

/-- RATIONAL PINS FOR EACH 3-POLYTOPE -/
theorem pinsFourR (O : Type) [Fintype O] (F : O → Fin 3 → ℝ) (hF : PU6.IsPolytope F) :
    ∃ (m : ℕ) (l K γ : ℝ) (u z : Fin m → ℝ) (q : Fin m → Option O), l ≠ 0 ∧ Pn4 K γ u z q ∧ Good4 u z q (fun f => ![l ^ 2 * F f 0, l * F f 1, l * F f 2, 0]) ∧ IsRat K ∧ (∀ j, IsRat (u j)) ∧ ∀ j, IsRat (z j) := by
  obtain ⟨m, l, K, γ, u, z, q, l0, P, G, -⟩ := PT4.Pb.pinsFour O F hF
  obtain ⟨K', γ', u', z', a, b, c⟩ := pins_rat P G
  exact ⟨m, l, K', γ', u', z', q, l0, a, b, c⟩

end PT4.Fm
