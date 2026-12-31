/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.StarFrame

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Step 4.d of [MF]. The theorems of this file are the steps of the following proof. `rows_row`: the rows have the properties that the proof uses. `rows_open`: all lists near them have these properties.
`corner_of_rows`: these properties give (A) and (B). `conv_pow` is the strict convexity of a sequence of powers.

Statement. For D ≥ 2 and each R ≥ 3 there are positive rational vectors a^1, …, a^R in R^D such that (A) the polyhedron T of all z ≥ 0 with ⟨a^r, z⟩ ≥
1 for all r is simple and each of the D + R inequalities gives a facet, and (B) a^1_s - 2 a^2_s + a^3_s ≠ 0 for all s; and all lists near this one
have the same properties.

Take a^r = (2^r, 2^(-r), …, 2^(-r)).

Facets. Fix r, and take z > 0 with z_1 = 2^(-r) and z_2 + … + z_D = 2^r. Then ⟨a^s, z⟩ = 2^(s-r) + 2^(r-s), and this is least only at s = r. So after
scaling, z is a point of T where only the inequality r is tight. This persists for all lists near this one. For the coordinate facet z_s = 0, set z_s
= 0 and take the other coordinates large: then only this inequality is tight.

Condition (B). In each coordinate s the sequence r ↦ a^r_s is strictly convex and strictly monotone, and this holds for all lists near this one.
Strict convexity at r = 2 is (B).

Simplicity. Let z be a point of T. Then z ≠ 0, and r ↦ ⟨a^r, z⟩ is a sum of strictly convex functions with factors z_s ≥ 0, not all 0. So it is
strictly convex, and its least value 1 is taken at two places at most. So at most two cuts r, r' are tight at z. Now take a linear relation between
the linear parts of the tight inequalities, with factors g_r, g_r' for the cuts and d_s for the tight coordinates (z_s = 0). Evaluate it at z: the
coordinate parts give 0 and each tight cut gives its factor, so g_r + g_r' = 0. Take a coordinate with z_s > 0; it is not tight, so g_r (a^r_s -
a^(r')_s) = 0, and by monotonicity g_r = 0. (If only one cut is tight, then g_r = 0 at once.) So all factors are 0, and the tight forms are
independent. This is simplicity.

=== STATEMENTS
* conv_pow : for a real x > 0 with x ≠ 1 and natural numbers i < j < l: (l - i) x^j < (l - j) x^i + (j - i) x^l.
* rows_row : let the finite set of the rows be numbered by an injective map n to the natural numbers. The rows (2^(n r), 2^(-n r), …, 2^(-n r)) with k + 2 entries satisfy `Rows n`: all entries are positive; the first entry increases and each other entry decreases strictly with the number of the row; each entry is a strictly convex function of the number of the row; for each row r there is a vector z with positive entries at which ⟨a^r, z⟩ is less than ⟨a^s, z⟩ for all other rows s.
* rows_open : if a list a of rows satisfies `Rows n`, then all lists in some neighbourhood of a satisfy it.
* corner_of_rows : let the rows be named by 0, 1, 2 and the members of a finite set, with an injective numbering that gives 0, 1, 2 their own numbers. If a list of rows satisfies `Rows n`, then it satisfies `CornerOK`, that is, (A) and (B) for the first three rows.
-/

/-!
# The corner with many facets, the rows `(2^r, 2^-r, …, 2^-r)`

The definitions and lemmas for a proof of Step 4.d of the paper "Universality for projective realization spaces of polytopes and the joint position of marked facets", which this paper cites as [MF]. `NamelessShapes/CutVectors.lean` uses them.
`Rows` is what the proof uses of the rows, `rows_row` says that the rows above have it, `rows_open` that all lists near them have it, and `corner_of_rows` gives the corner.

HAND PROOF. (1) For `x > 0`, `x ≠ 1` and `i < j < l`, the sequence `x^i` is strictly convex, so `(l - i) x^j < (l - j) x^i + (j - i) x^l` (`conv_pow`). (2) So the rows `a^r = (2^r, 2^-r, …, 2^-r)` have strictly monotone and strictly convex coordinate sequences. At the point with the first coordinate
`2^-r` and the other coordinates of sum `2^r` the row `r'` has the value `2^(r'-r) + 2^(r-r')`, and this is least, equal to `2`, for `r' = r` only (`rows_row`). (3) All conditions of `Rows` are finitely many strict inequalities between continuous functions of the list, if the points in the last condition are
kept fixed; so they hold for all lists near the given one (`rows_open`). (4) Let the list have `Rows`, and let `z ≥ 0` satisfy `⟨a^r, z⟩ ≥ 1` for all `r`. Then `z ≠ 0`, so `r ↦ ⟨a^r, z⟩` is strictly convex and at most two cuts are tight at `z`. Let `d_s + ∑_r g_r a^r_s = 0` for all `s`, where `d_s = 0`
if `z_s ≠ 0` and `g_r = 0` if the cut `r` is not tight. The product with `z` gives `∑ g_r = 0`. So if some `g_r` is not `0`, exactly two of them are not `0`, and they are opposite; at a coordinate `s` with `z_s > 0` this gives `a^r_s = a^r'_s`, and the monotone sequences exclude this. So all `g_r` and all `d_s`
are `0`: the tight forms are independent. (5) A point with `z_s = 0` and the other coordinates large is strictly inside all cuts. A multiple of the point where the cut `r` alone is least lies on the cut `r` and strictly inside the others. At each coordinate `s` the number `a^1_s - 2 a^2_s + a^3_s` of the first three rows is not `0`, by strict convexity.
These are the conditions of a corner (`corner_of_rows`).

FIDELITY. This is a support file and it states no printed result. It serves Step 4.d of [MF].
-/

open Filter Topology PT4.Dm PT4.Fp PT4.Fdm PLM3

namespace MarkedFacetsShort.CornerCuts

variable {k : ℕ} {ι : Type} [Fintype ι]

/-- what the proof uses of the rows; `n r` is the number `r` of a row. Each coordinate sequence is strictly monotone and strictly convex, and each cut has a positive point where it alone is least. -/
structure Rows (n : ι → ℕ) (α : ι → Fin (k + 2) → ℝ) : Prop where
  pos : ∀ r s, 0 < α r s
  up : ∀ r r', n r < n r' → α r 0 < α r' 0
  down : ∀ r r', n r < n r' → ∀ s : Fin (k + 1), α r' s.succ < α r s.succ
  conv : ∀ r r' r'', n r < n r' → n r' < n r'' → ∀ s, ((n r'' : ℝ) - n r) * α r' s < ((n r'' : ℝ) - n r') * α r s + ((n r' : ℝ) - n r) * α r'' s
  least : ∀ r, ∃ z : Fin (k + 2) → ℝ, (∀ s, 0 < z s) ∧ ∀ r', r' ≠ r → ∑ s, α r s * z s < ∑ s, α r' s * z s

/-- the rows `a^r = (2^r, 2^-r, .., 2^-r)` -/
noncomputable def row (n : ι → ℕ) (r : ι) : Fin (k + 2) → ℝ := Fin.cons ((2 : ℝ) ^ n r) fun _ => ((2 : ℝ) ^ n r)⁻¹

theorem conv_pow {x : ℝ} (x0 : 0 < x) (x1 : x ≠ 1) {i j l : ℕ} (h1 : i < j) (h2 : j < l) : ((l : ℝ) - i) * x ^ j < ((l : ℝ) - j) * x ^ i + ((j : ℝ) - i) * x ^ l := by
  -- strict convexity of the exponential sequence
  have sc : StrictConvexOn ℝ Set.univ fun t : ℝ => x ^ t := by
    refine ⟨convex_univ, fun s _ t _ hst p q hp hq hpq => ?_⟩
    simp only [Real.rpow_def_of_pos x0, smul_eq_mul]
    have ne : Real.log x * s ≠ Real.log x * t := fun e => hst (mul_left_cancel₀ (Real.log_ne_zero_of_pos_of_ne_one x0 x1) e)
    have := strictConvexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ne hp hq hpq
    simp only [smul_eq_mul] at this
    rwa [show Real.log x * (p * s + q * t) = p * (Real.log x * s) + q * (Real.log x * t) by ring]
  have h1' : (i : ℝ) < j := by exact_mod_cast h1
  have h2' : (j : ℝ) < l := by exact_mod_cast h2
  have d : (0 : ℝ) < l - i := by linarith
  have pa : 0 < ((l : ℝ) - j) / ((l : ℝ) - i) := div_pos (by linarith) d
  have pb : 0 < ((j : ℝ) - i) / ((l : ℝ) - i) := div_pos (by linarith) d
  have pab : ((l : ℝ) - j) / ((l : ℝ) - i) + ((j : ℝ) - i) / ((l : ℝ) - i) = 1 := by field_simp; ring
  have := sc.2 (Set.mem_univ (i : ℝ)) (Set.mem_univ (l : ℝ)) (h1'.trans h2').ne pa pb pab
  simp only [smul_eq_mul] at this
  rw [show ((l : ℝ) - j) / (l - i) * i + (j - i) / (l - i) * l = j by field_simp; ring, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast] at this
  have t := mul_lt_mul_of_pos_left this d
  calc _ < _ := t
    _ = _ := by field_simp

omit [Fintype ι] in
theorem rows_row (n : ι → ℕ) (hn : Function.Injective n) : Rows n (row n : ι → Fin (k + 2) → ℝ) where
  pos r s := by refine Fin.cases ?_ (fun s => ?_) s <;> simp [row]
  up r r' h := by simpa [row] using pow_lt_pow_right₀ (one_lt_two) h
  down r r' h s := by simpa [row] using inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (one_lt_two (α := ℝ)) h)
  conv r r' r'' h h' s := by
    refine Fin.cases ?_ (fun s => ?_) s
    · simpa [row] using conv_pow two_pos (by norm_num) h h'
    · have := conv_pow (x := (2 : ℝ)⁻¹) (by norm_num) (by norm_num) h h'
      simpa [row, inv_pow] using this
  least r := by
    -- z_1 = 2^-r and the other coordinates have the sum 2^r
    have e : ∀ r', ∑ s, (row n r' : Fin (k + 2) → ℝ) s * (Fin.cons ((2 : ℝ) ^ n r)⁻¹ fun _ : Fin (k + 1) => (2 : ℝ) ^ n r / (k + 1) : Fin (k + 2) → ℝ) s = 2 ^ n r' / 2 ^ n r + 2 ^ n r / 2 ^ n r' := fun r' => by
      rw [Fin.sum_univ_succ]
      simp only [row, Fin.cons_zero, Fin.cons_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp
    refine ⟨Fin.cons ((2 : ℝ) ^ n r)⁻¹ fun _ => (2 : ℝ) ^ n r / (k + 1), fun s => ?_, fun r' h => ?_⟩
    · refine Fin.cases ?_ (fun s => ?_) s
      · simp
      · simp only [Fin.cons_succ]; positivity
    · rw [e, e]
      have p : (0 : ℝ) < 2 ^ n r := by positivity
      have p' : (0 : ℝ) < 2 ^ n r' := by positivity
      have ne : (2 : ℝ) ^ n r' ≠ 2 ^ n r := fun q => h (hn (pow_right_injective₀ two_pos (by norm_num) q))
      rw [div_self p.ne', div_add_div _ _ p.ne' p'.ne', lt_div_iff₀ (mul_pos p p')]
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 ne)]

/-- all lists near a list with `Rows` have it -/
theorem rows_open (n : ι → ℕ) {a : ι → Fin (k + 2) → ℝ} (h : Rows n a) : ∀ᶠ α in 𝓝 a, Rows n α := by
  have c : ∀ r s, Continuous fun α : ι → Fin (k + 2) → ℝ => α r s := fun r s => by fun_prop
  have lt : ∀ {f g : (ι → Fin (k + 2) → ℝ) → ℝ}, Continuous f → Continuous g → f a < g a → ∀ᶠ α in 𝓝 a, f α < g α := fun hf hg h => (isOpen_lt hf hg).mem_nhds h
  have e1 : ∀ᶠ α in 𝓝 a, ∀ r s, 0 < α r s := eventually_all.2 fun r => eventually_all.2 fun s => lt continuous_const (c r s) (h.pos r s)
  have e2 : ∀ᶠ α in 𝓝 a, ∀ r r', n r < n r' → α r 0 < α r' 0 := eventually_all.2 fun r => eventually_all.2 fun r' => eventually_imp_distrib_left.2 fun q => lt (c _ _) (c _ _) (h.up r r' q)
  have e3 : ∀ᶠ α in 𝓝 a, ∀ r r', n r < n r' → ∀ s : Fin (k + 1), α r' s.succ < α r s.succ :=
    eventually_all.2 fun r => eventually_all.2 fun r' => eventually_imp_distrib_left.2 fun q => eventually_all.2 fun s => lt (c _ _) (c _ _) (h.down r r' q s)
  have e4 : ∀ᶠ α in 𝓝 a, ∀ r r' r'', n r < n r' → n r' < n r'' → ∀ s, ((n r'' : ℝ) - n r) * α r' s < ((n r'' : ℝ) - n r') * α r s + ((n r' : ℝ) - n r) * α r'' s :=
    eventually_all.2 fun r => eventually_all.2 fun r' => eventually_all.2 fun r'' => eventually_imp_distrib_left.2 fun q => eventually_imp_distrib_left.2 fun q' => eventually_all.2 fun s =>
      lt (by fun_prop) (by fun_prop) (h.conv r r' r'' q q' s)
  have e5 : ∀ᶠ α in 𝓝 a, ∀ r, ∃ z : Fin (k + 2) → ℝ, (∀ s, 0 < z s) ∧ ∀ r', r' ≠ r → ∑ s, α r s * z s < ∑ s, α r' s * z s := eventually_all.2 fun r => by
    obtain ⟨z, z0, hz⟩ := h.least r
    have : ∀ᶠ α in 𝓝 a, ∀ r', r' ≠ r → ∑ s, α r s * z s < ∑ s, α r' s * z s := eventually_all.2 fun r' => eventually_imp_distrib_left.2 fun q => lt (by fun_prop) (by fun_prop) (hz r' q)
    exact this.mono fun α hα => ⟨z, z0, hα⟩
  filter_upwards [e1, e2, e3, e4, e5] with α h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

variable {μ : Type} [Fintype μ]

theorem corner_of_rows {n : Fin 3 ⊕ μ → ℕ} (hn : Function.Injective n) (n0 : ∀ i : Fin 3, n (.inl i) = i) {α : Fin 3 ⊕ μ → Fin (k + 2) → ℝ} (h : Rows n α) : CornerOK α where
  pos := h.pos
  simple z z0 hz d g hd hg h2 := by
    -- at a feasible z the function r ↦ ⟨a^r, z⟩ is strictly convex, so at most two cuts are tight
    obtain ⟨s0, hs0⟩ : ∃ s, 0 < z s := by
      by_contra q
      push Not at q
      have := hz (.inl 0)
      rw [Finset.sum_eq_zero fun s _ => by rw [le_antisymm (q s) (z0 s), mul_zero]] at this
      linarith
    have two : ∀ r r' r'', n r < n r' → n r' < n r'' → g r ≠ 0 → g r' ≠ 0 → g r'' = 0 := fun r r' r'' q q' k1 k2 => by
      by_contra k3
      have t1 : ∑ s, α r s * z s = 1 := by by_contra q; exact k1 (hg _ q)
      have t2 : ∑ s, α r' s * z s = 1 := by by_contra q; exact k2 (hg _ q)
      have t3 : ∑ s, α r'' s * z s = 1 := by by_contra q; exact k3 (hg _ q)
      have : ∑ s, ((n r'' : ℝ) - n r) * α r' s * z s < ∑ s, (((n r'' : ℝ) - n r') * α r s + ((n r' : ℝ) - n r) * α r'' s) * z s :=
        Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_right (h.conv r r' r'' q q' s).le (z0 s)) ⟨s0, Finset.mem_univ _, mul_lt_mul_of_pos_right (h.conv r r' r'' q q' s0) hs0⟩
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, t1, t2, t3] at this
      linarith
    -- the numbers g sum to 0
    have sg : ∑ r, g r = 0 := by
      have e : ∑ s, (d s + ∑ r, g r * α r s) * z s = ∑ r, g r := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun s => d s * z s) fun s _ => by by_cases q : z s = 0; exacts [by rw [q, mul_zero], by rw [hd s q, zero_mul]], zero_add, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [mul_assoc, ← Finset.mul_sum]
        by_cases q : ∑ s, α r s * z s = 1
        · rw [q, mul_one]
        · rw [hg r q, zero_mul]
      rw [← e]; exact Finset.sum_eq_zero fun s _ => by rw [h2 s, zero_mul]
    have g0 : ∀ r, g r = 0 := by
      by_contra q
      push Not at q
      obtain ⟨r, hr⟩ := q
      -- a second tight cut
      obtain ⟨r', hr', rr⟩ : ∃ r', g r' ≠ 0 ∧ r' ≠ r := by
        by_contra q
        push Not at q
        rw [Finset.sum_eq_single r (fun b _ hb => by by_contra k; exact hb (q b k)) (by simp)] at sg
        exact hr sg
      -- no third one
      have no : ∀ t, t ≠ r → t ≠ r' → g t = 0 := fun t t1 t2 => by
        have o1 : n t ≠ n r := fun e => t1 (hn e)
        have o2 : n t ≠ n r' := fun e => t2 (hn e)
        have o3 : n r' ≠ n r := fun e => rr (hn e)
        by_contra k
        rcases lt_or_gt_of_ne o1 with a | a <;> rcases lt_or_gt_of_ne o2 with b | b <;> rcases lt_or_gt_of_ne o3 with c | c
        · exact hr (two t r' r b c k hr')
        · exact hr' (two t r r' a c k hr)
        · exact hr (two r' t r b a hr' k)
        · omega
        · omega
        · exact hr' (two r t r' a b hr k)
        · exact k (two r' r t c a hr' hr)
        · exact k (two r r' t c b hr hr')
      have pair : ∀ s, d s + (g r * α r s + g r' * α r' s) = 0 := fun s => by
        have := h2 s
        rwa [Finset.sum_eq_add r r' rr.symm (fun t _ ht => by rw [no t ht.1 ht.2, zero_mul]) (by simp) (by simp)] at this
      have gg : g r + g r' = 0 := by
        rwa [Finset.sum_eq_add r r' rr.symm (fun t _ ht => no t ht.1 ht.2) (by simp) (by simp)] at sg
      -- compare the coordinate s0, where the rows differ by monotonicity
      have c0 := pair s0
      rw [hd s0 hs0.ne'] at c0
      have : g r * (α r s0 - α r' s0) = 0 := by linear_combination c0 - α r' s0 * gg
      have ne : α r s0 ≠ α r' s0 := by
        have : n r ≠ n r' := fun e => rr (hn e).symm
        refine Fin.cases ?_ (fun s => ?_) s0
        · rcases lt_or_gt_of_ne this with q | q
          exacts [(h.up _ _ q).ne, (h.up _ _ q).ne']
        · rcases lt_or_gt_of_ne this with q | q
          exacts [(h.down _ _ q s).ne', (h.down _ _ q s).ne]
      exact (mul_ne_zero hr (sub_ne_zero.2 ne)) this
    exact ⟨fun s => by have := h2 s; simpa [g0] using this, g0⟩
  fz s := by
    -- take the other coordinates large
    classical
    obtain ⟨s1, hs1⟩ : ∃ s1 : Fin (k + 2), s1 ≠ s := exists_ne s
    obtain ⟨M, M0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ r, 1 < α r s1 * M := by
      refine ⟨1 + ∑ r, (α r s1)⁻¹, by have := Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) => (inv_pos.2 (h.pos r s1)).le; linarith, fun r => ?_⟩
      have := Finset.single_le_sum (f := fun r => (α r s1)⁻¹) (fun r _ => (inv_pos.2 (h.pos r s1)).le) (Finset.mem_univ r)
      have q := h.pos r s1
      calc (1 : ℝ) = α r s1 * (α r s1)⁻¹ := (mul_inv_cancel₀ q.ne').symm
        _ < _ := mul_lt_mul_of_pos_left (by linarith) q
    refine ⟨fun s' => if s' = s then 0 else M, by simp, fun s' q => by simp [q, M0], fun r => ?_⟩
    have := Finset.single_le_sum (f := fun s' => α r s' * (if s' = s then (0 : ℝ) else M)) (fun i _ => mul_nonneg (h.pos r i).le (by split_ifs; exacts [le_rfl, M0.le])) (Finset.mem_univ s1)
    simp only [hs1, ite_false] at this
    linarith [hM r]
  fa r := by
    -- scale the point where the cut r alone is least
    obtain ⟨z, z0, hz⟩ := h.least r
    have p : 0 < ∑ s, α r s * z s := Finset.sum_pos (fun s _ => mul_pos (h.pos r s) (z0 s)) ⟨0, Finset.mem_univ _⟩
    have e : ∀ r', ∑ s, α r' s * (z s / ∑ s, α r s * z s) = (∑ s, α r' s * z s) / ∑ s, α r s * z s := fun r' => by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun s _ => by ring
    refine ⟨fun s => z s / ∑ s, α r s * z s, fun s => div_pos (z0 s) p, by rw [e, div_self p.ne'], fun r' q => ?_⟩
    rw [e, lt_div_iff₀ p, one_mul]; exact hz r' q
  B s := by
    have := h.conv (.inl 0) (.inl 1) (.inl 2) (by rw [n0, n0]; decide) (by rw [n0, n0]; decide) s
    rw [n0, n0, n0] at this
    norm_num at this
    intro q; linarith

end MarkedFacetsShort.CornerCuts
