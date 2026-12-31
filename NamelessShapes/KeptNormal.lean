/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.KeptCarrier

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

The normal form of a family of convex polygons

=== HAND PROOF
Let `w_k = (1, F_k)` be the vectors of a convex `n`-gon and `u_k = (1, cos 2πk/n, sin 2πk/n)`. Put `B z = (1/n) ∑_k ⟨u_k, z⟩ w_k`.
(1) `edg_sign`: all determinants `det(w_a, w_(a+s), w_(a+t))`, `0 < s < t < n`, have one sign. For `s = 1` this is the edge at `a, a + 1`; the signs at neighbours `a` agree because the triple `a, a+1, a+2` belongs to both edges. For `s ≥ 2` it follows by induction on `t` from `[a,a+1,t][a,s,t+1] = [a,a+1,s][a,t,t+1] + [a,a+1,t+1][a,s,t]`.
(2) The regular `n`-gon is convex: the form at the edge `k, k+1` has at `k + j` the value `2 sin(jπ/n) sin((j-1)π/n)`.
(3) `B` is injective: if `B z = 0`, then `∑_(i,j,k) det(w_i,w_j,w_k) det(u_i,u_j,u_k) z = 3 ∑ det(w_i,w_j,w_k) ⟨u_k, z⟩ (u_i × u_j) = 0`; by (1) and (2) all the products have one sign and that of a triple of distinct names is not `0`, so `z = 0`.
(4) `B` keeps the first coordinate, because `∑ cos = ∑ sin = 0`. So `B⁻¹ w_k = (1, q_k)`, and Cramer's rule gives `q_k` as a rational function of the coordinates of the `F_j`, `cos 2πj/n` and `sin 2πj/n`.
(5) If a linear map `A` carries `w_k` to `w'_(d k)`, then `A B = B' t(d)`, because `⟨u_(d k), t(d) z⟩ = ⟨u_k, z⟩`; so `q'_(d k) = t(d) q_k`.

=== FIDELITY
This is Lemma 8.17 of the text, for the polygon that is scaled first (`FF` in `KeptTools`).
-/

open Module Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NamelessShapes.KeptExact
open PT4.Dm (EV)
open NamelessShapes.KeptPolygon (dact dact_r dact_sr two_ne one_ne third_name IsPolygon)

/-! ## 1. All triples of a convex polygon have one orientation -/

theorem d3_rot (a b c : EV 3) : d3 b c a = d3 a b c := by rw [d3_eq, d3_eq]; ring
theorem d3_self1 (a b : EV 3) : d3 a a b = 0 := by rw [d3_eq]; ring
theorem d3_self2 (a b : EV 3) : d3 a b b = 0 := by rw [d3_eq]; ring
theorem d3_self3 (a b : EV 3) : d3 a b a = 0 := by rw [d3_eq]; ring
theorem d3_pl (a b s t t' : EV 3) : d3 a b t * d3 a s t' = d3 a b s * d3 a t t' + d3 a b t' * d3 a s t := by
  simp only [d3_eq]; ring

section
variable {n : ℕ} [NeZero n]

theorem cast_ne {s t : ℕ} (hs : s < n) (ht : t < n) (h : s ≠ t) : (s : ZMod n) ≠ t := fun q => h (by
  have := congrArg ZMod.val q; rwa [ZMod.val_natCast_of_lt hs, ZMod.val_natCast_of_lt ht] at this)

/-- the determinants at one edge have one sign -/
theorem edge_sign (hn : 3 ≤ n) {w : ZMod n → EV 3} (h : Edg w) (k : ZMod n) : ∃ r : ℝ, r ≠ 0 ∧ ∀ m, m ≠ k → m ≠ k + 1 → 0 < r * d3 (w k) (w (k + 1)) (w m) := by
  obtain ⟨S0, f, hf, e⟩ := h.sum_ne hn k
  refine ⟨_, inv_ne_zero S0, fun m a b => ?_⟩
  rw [← lE_dot, e]
  exact lt_of_le_of_ne (hf m).1 fun q => ((hf m).2.1 q.symm).elim a b

theorem edg_sign (hn : 3 ≤ n) {w : ZMod n → EV 3} (h : Edg w) : ∃ e : ℝ, ∀ (a : ZMod n) (s t : ℕ), 0 < s → s < t → t < n → 0 < e * d3 (w a) (w (a + s)) (w (a + t)) := by
  choose r r0 hr using edge_sign hn h
  have h1 : (1 : ZMod n) ≠ 0 := one_ne hn
  have h2 : (2 : ZMod n) ≠ 0 := two_ne hn
  -- the sign at 0
  let e : ZMod n → ℝ := fun k => d3 (w k) (w (k + 1)) (w (k + 1 + 1))
  have st : ∀ k m, m ≠ k → m ≠ k + 1 → 0 < e k * d3 (w k) (w (k + 1)) (w m) := fun k m a b => by
    have p1 := hr k (k + 1 + 1) (fun q => h2 (by linear_combination q)) (fun q => h1 (by linear_combination q))
    have p2 := hr k m a b
    have : 0 < (r k * r k) * (e k * d3 (w k) (w (k + 1)) (w m)) := by
      have := mul_pos p1 p2
      calc 0 < _ := this
        _ = _ := by simp only [e]; ring
    exact (pos_iff_pos_of_mul_pos this).1 (mul_self_pos.2 (r0 k))
  have nx : ∀ k, 0 < e k * e (k + 1) := fun k => by
    have := st (k + 1) k (fun q => h1 (by linear_combination -q)) (fun q => h2 (by linear_combination -q))
    rw [d3_rot] at this; rw [mul_comm]; exact this
  have gl : ∀ m : ℕ, 0 < e 0 * e (m : ZMod n) := fun m => by
    induction m with
    | zero =>
      have := nx 0
      rw [Nat.cast_zero]; exact mul_self_pos.2 fun q => by rw [q, zero_mul] at this; exact this.false
    | succ m ih =>
      have := mul_pos ih (nx m)
      have p : 0 < (e m * e m) * (e 0 * e (m + 1)) := by calc 0 < _ := this
                                                          _ = _ := by ring
      rw [Nat.cast_succ]
      exact (pos_iff_pos_of_mul_pos p).1 (mul_self_pos.2 fun q => by rw [q, mul_zero] at ih; exact ih.false)
  have E : ∀ k m, m ≠ k → m ≠ k + 1 → 0 < e 0 * d3 (w k) (w (k + 1)) (w m) := fun k m a b => by
    have p1 := gl k.val
    rw [ZMod.natCast_zmod_val] at p1
    have p2 := st k m a b
    have p : 0 < (e k * e k) * (e 0 * d3 (w k) (w (k + 1)) (w m)) := by calc 0 < _ := mul_pos p1 p2
                                                                        _ = _ := by ring
    exact (pos_iff_pos_of_mul_pos p).1 (mul_self_pos.2 fun q => by rw [q, mul_zero] at p1; exact p1.false)
  refine ⟨e 0, fun a s t s0 st' tn => ?_⟩
  have A1 : ∀ m : ℕ, 2 ≤ m → m < n → 0 < e 0 * d3 (w a) (w (a + 1)) (w (a + m)) := fun m m2 mn => by
    refine E a _ (fun q => ?_) (fun q => ?_)
    · have : (m : ZMod n) = ((0 : ℕ) : ZMod n) := by rw [Nat.cast_zero]; linear_combination q
      exact cast_ne mn (by omega) (by omega) this
    · have : (m : ZMod n) = ((1 : ℕ) : ZMod n) := by rw [Nat.cast_one]; linear_combination q
      exact cast_ne mn (by omega) (by omega) this
  rcases Nat.lt_or_ge s 2 with s2 | s2
  · obtain rfl : s = 1 := by omega
    rw [Nat.cast_one]; exact A1 t (by omega) tn
  · -- induction on t
    have key : ∀ j : ℕ, s + j < n → 0 ≤ e 0 * d3 (w a) (w (a + s)) (w (a + (s + j : ℕ))) ∧ (0 < j → 0 < e 0 * d3 (w a) (w (a + s)) (w (a + (s + j : ℕ)))) := fun j => by
      induction j with
      | zero => intro _; rw [add_zero, d3_self2, mul_zero]; exact ⟨le_rfl, fun q => absurd q (lt_irrefl _)⟩
      | succ j ih =>
        intro hj
        have ih := (ih (by omega)).1
        have b1 := A1 (s + j) (by omega) (by omega)
        have b2 := A1 s s2 (by omega)
        have b3 := A1 (s + (j + 1)) (by omega) hj
        have cs : (a : ZMod n) + ((s + (j + 1) : ℕ) : ZMod n) = a + ((s + j : ℕ) : ZMod n) + 1 := by push_cast; ring
        have b4 : 0 < e 0 * d3 (w a) (w (a + (s + j : ℕ))) (w (a + (s + (j + 1) : ℕ))) := by
          have := E (a + (s + j : ℕ)) a (fun q => ?_) (fun q => ?_)
          · rw [← cs, d3_rot] at this; exact this
          · have : ((s + j : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by rw [Nat.cast_zero]; linear_combination -q
            exact cast_ne (by omega) (by omega) (by omega) this
          · have : ((s + (j + 1) : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
              rw [Nat.cast_zero]; rw [← cs] at q; linear_combination -q
            exact cast_ne hj (by omega) (by omega) this
        have pl := d3_pl (w a) (w (a + 1)) (w (a + s)) (w (a + (s + j : ℕ))) (w (a + (s + (j + 1) : ℕ)))
        have : 0 < (e 0 * d3 (w a) (w (a + 1)) (w (a + (s + j : ℕ)))) * (e 0 * d3 (w a) (w (a + s)) (w (a + (s + (j + 1) : ℕ)))) := by
          calc 0 < _ := add_pos_of_pos_of_nonneg (mul_pos b2 b4) (mul_nonneg b3.le ih)
            _ = _ := by linear_combination -(e 0 * e 0) * pl
        have := (pos_iff_pos_of_mul_pos this).1 b1
        exact ⟨this.le, fun _ => this⟩
    have := (key (t - s) (by omega)).2 (by omega)
    rwa [Nat.add_sub_cancel' st'.le] at this

/-- the products of the determinants of two convex polygons have one sign -/
theorem two_sign (hn : 3 ≤ n) {w u : ZMod n → EV 3} (h : Edg w) (hu : Edg u) : ∃ e : ℝ, (∀ i j k, 0 ≤ e * (d3 (w i) (w j) (w k) * d3 (u i) (u j) (u k))) ∧ 0 < e * (d3 (w 0) (w 1) (w 2) * d3 (u 0) (u 1) (u 2)) := by
  obtain ⟨e, he⟩ := edg_sign hn h
  obtain ⟨e', he'⟩ := edg_sign hn hu
  have P : ∀ a s t, 0 < s → s < t → t < n → 0 < e * e' * (d3 (w a) (w (a + s)) (w (a + t)) * d3 (u a) (u (a + s)) (u (a + t))) := fun a s t x y z => by
    calc 0 < _ := mul_pos (he a s t x y z) (he' a s t x y z)
      _ = _ := by ring
  refine ⟨e * e', fun i j k => ?_, ?_⟩
  · have j' : j = i + ((j - i).val : ℕ) := by rw [ZMod.natCast_zmod_val]; ring
    have k' : k = i + ((k - i).val : ℕ) := by rw [ZMod.natCast_zmod_val]; ring
    have sn := ZMod.val_lt (j - i)
    have tn := ZMod.val_lt (k - i)
    generalize (j - i).val = s at *
    generalize (k - i).val = t at *
    subst j' k'
    rcases Nat.eq_zero_or_pos s with rfl | s0
    · rw [Nat.cast_zero, add_zero, d3_self1, zero_mul, mul_zero]
    rcases Nat.eq_zero_or_pos t with rfl | t0
    · rw [Nat.cast_zero, add_zero, d3_self3, zero_mul, mul_zero]
    rcases lt_trichotomy s t with q | rfl | q
    · exact (P i s t s0 q tn).le
    · rw [d3_self2, zero_mul, mul_zero]
    · have := (P i t s t0 q sn).le
      have f1 : ∀ a b c : EV 3, d3 a b c = -d3 a c b := fun a b c => by rw [d3_eq, d3_eq]; ring
      rw [f1 (w i), f1 (u i), neg_mul_neg] at this; exact this
  · have := P 0 1 2 one_pos (by norm_num) (by omega)
    rw [zero_add, zero_add, Nat.cast_one] at this; exact this

/-! ## 2. The regular polygon -/

/-- the vectors `(1, cos 2πk/n, sin 2πk/n)` -/
noncomputable def uh (k : ZMod n) : EV 3 := ![1, cu k, su k]

theorem cs_val (k : ZMod n) : cu k = Real.cos (2 * (k.val * (Real.pi / n))) ∧ su k = Real.sin (2 * (k.val * (Real.pi / n))) := by
  have e : (ZMod.toCircle k : ℂ) = Complex.exp (((2 * (k.val * (Real.pi / n)) : ℝ) : ℂ) * Complex.I) := by
    rw [ZMod.toCircle_apply]; congr 1; push_cast; ring
  unfold cu su
  rw [e, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; exact ⟨rfl, rfl⟩

theorem uh_edg (hn : 3 ≤ n) : Edg (uh (n := n)) := fun k => by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set θ : ℝ := Real.pi / n with hθ
  have θ0 : 0 < θ := div_pos Real.pi_pos n0
  have θn : n * θ = Real.pi := by rw [hθ]; field_simp
  refine ⟨![Real.cos θ, -(Real.cos θ * cu k - Real.sin θ * su k), -(Real.sin θ * cu k + Real.cos θ * su k)], fun m => ?_⟩
  obtain ⟨c1, s1⟩ := cs_val (m - k)
  have c2 : cu (m - k) = cu m * cu k + su m * su k := by rw [sub_eq_add_neg, cu_add, cu_neg, su_neg]; ring
  have s2 : su (m - k) = su m * cu k - cu m * su k := by rw [sub_eq_add_neg, su_add, cu_neg, su_neg]; ring
  set j := (m - k).val with hj
  have jn : j < n := ZMod.val_lt _
  have mj : m = k + (j : ZMod n) := by rw [hj, ZMod.natCast_zmod_val]; ring
  have V : (![Real.cos θ, -(Real.cos θ * cu k - Real.sin θ * su k), -(Real.sin θ * cu k + Real.cos θ * su k)] : EV 3) ⬝ᵥ uh m = 2 * (Real.sin (j * θ) * Real.sin ((j - 1) * θ)) := by
    have e1 : (![Real.cos θ, -(Real.cos θ * cu k - Real.sin θ * su k), -(Real.sin θ * cu k + Real.cos θ * su k)] : EV 3) ⬝ᵥ uh m = Real.cos θ - (Real.cos θ * cu (m - k) + Real.sin θ * su (m - k)) := by
      rw [dot3, c2, s2]; simp [uh]; ring
    rw [e1, c1, s1, Real.cos_two_mul, Real.sin_two_mul, show ((j : ℝ) - 1) * θ = j * θ - θ by ring, Real.sin_sub]
    have := Real.sin_sq_add_cos_sq (j * θ)
    linear_combination (-2 * Real.cos θ) * this
  rw [V]
  rcases Nat.eq_zero_or_pos j with q | q
  · rw [q] at mj ⊢
    rw [Nat.cast_zero, zero_mul, Real.sin_zero, zero_mul, mul_zero]
    exact ⟨le_rfl, fun _ => Or.inl (by rw [mj, Nat.cast_zero, add_zero]), fun _ => rfl⟩
  have jr : (1 : ℝ) ≤ j := by exact_mod_cast q
  have jr' : (j : ℝ) < n := by exact_mod_cast jn
  have p1 : 0 < Real.sin (j * θ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [← θn]; exact mul_lt_mul_of_pos_right jr' θ0)
  rcases Nat.lt_or_ge j 2 with q2 | q2
  · have j1 : j = 1 := by omega
    rw [j1] at mj ⊢
    rw [Nat.cast_one, sub_self, zero_mul, Real.sin_zero, mul_zero, mul_zero]
    exact ⟨le_rfl, fun _ => Or.inr (by rw [mj, Nat.cast_one]), fun _ => rfl⟩
  · have jr2 : (2 : ℝ) ≤ j := by exact_mod_cast q2
    have p2 : 0 < Real.sin ((j - 1) * θ) := Real.sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) θ0) (by rw [← θn]; exact mul_lt_mul_of_pos_right (by linarith) θ0)
    have p := mul_pos two_pos (mul_pos p1 p2)
    refine ⟨p.le, fun q => absurd q p.ne', ?_⟩
    rintro (r | r)
    · exfalso; refine cast_ne jn (by omega) (show j ≠ 0 by omega) ?_
      rw [Nat.cast_zero]; linear_combination r - mj
    · exfalso; refine cast_ne jn (by omega) (show j ≠ 1 by omega) ?_
      rw [Nat.cast_one]; linear_combination r - mj

theorem cs_sum (hn : 3 ≤ n) : ∑ k : ZMod n, cu k = 0 ∧ ∑ k : ZMod n, su k = 0 := by
  have h1 : ∑ k : ZMod n, cu k = ∑ k : ZMod n, cu (k + 1) := (Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) cu).symm
  have h2 : ∑ k : ZMod n, su k = ∑ k : ZMod n, su (k + 1) := (Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) su).symm
  simp only [cu_add, su_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul] at h1 h2
  have c := cs_sq (1 : ZMod n)
  have c1 : cu (1 : ZMod n) ≠ 1 := fun q => one_ne hn (cs_inj q (by rw [q] at c; exact mul_self_eq_zero.1 (by linarith)))
  generalize ∑ k : ZMod n, cu k = C at *
  generalize ∑ k : ZMod n, su k = S at *
  generalize cu (1 : ZMod n) = a at *
  generalize su (1 : ZMod n) = b at *
  have d : 2 * (1 - a) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.2 (Ne.symm c1))
  constructor
  · refine (mul_eq_zero.1 (?_ : 2 * (1 - a) * C = 0)).resolve_left d
    linear_combination (1 - a) * h1 - b * h2 - C * c
  · refine (mul_eq_zero.1 (?_ : 2 * (1 - a) * S = 0)).resolve_left d
    linear_combination (1 - a) * h2 + b * h1 - S * c

/-! ## 3. The map B and the normal form -/

noncomputable def Bm (w : ZMod n → EV 3) : EV 3 →ₗ[ℝ] EV 3 where
  toFun z := (n : ℝ)⁻¹ • ∑ k, (uh k ⬝ᵥ z) • w k
  map_add' z z' := by simp only [dotProduct_add, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' t z := by simp only [dotProduct_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]; rw [smul_comm]

theorem Bm_ap (w : ZMod n → EV 3) (z : EV 3) : Bm w z = (n : ℝ)⁻¹ • ∑ k, (uh k ⬝ᵥ z) • w k := rfl

theorem dual3 (a b c z : EV 3) : d3 a b c • z = (a ⬝ᵥ z) • cr b c + (b ⬝ᵥ z) • cr c a + (c ⬝ᵥ z) • cr a b := by
  funext i; fin_cases i <;> simp [d3_eq, cr, dot3] <;> ring

theorem Bm_inj (hn : 3 ≤ n) {w : ZMod n → EV 3} (h : Edg w) : Function.Injective (Bm w) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  have nn : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast NeZero.ne n)
  have z0 : ∑ k, (uh k ⬝ᵥ z) • w k = 0 := (smul_eq_zero.1 ((Bm_ap w z).symm.trans hz)).resolve_left nn
  have K : ∀ i j, ∑ k, d3 (w i) (w j) (w k) * (uh k ⬝ᵥ z) = 0 := fun i j => by
    have := congrArg (fun v => cr (w i) (w j) ⬝ᵥ v) z0
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_zero] at this
    rw [← this]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have T : (∑ i, ∑ j, ∑ k, d3 (w i) (w j) (w k) * d3 (uh i) (uh j) (uh k)) • z = 0 := by
    have e1 : ∑ i, ∑ j, ∑ k, (d3 (w i) (w j) (w k) * (uh k ⬝ᵥ z)) • cr (uh i) (uh j) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.sum_smul, K, zero_smul]
    have e2 : ∑ i, ∑ j, ∑ k, (d3 (w i) (w j) (w k) * (uh j ⬝ᵥ z)) • cr (uh k) (uh i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.sum_smul, show ∑ j, d3 (w i) (w j) (w k) * (uh j ⬝ᵥ z) = ∑ j, d3 (w k) (w i) (w j) * (uh j ⬝ᵥ z) from Finset.sum_congr rfl fun j _ => by rw [d3_rot (w k)], K, zero_smul]
    have e3 : ∑ i, ∑ j, ∑ k, (d3 (w i) (w j) (w k) * (uh i ⬝ᵥ z)) • cr (uh j) (uh k) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.sum_smul, show ∑ i, d3 (w i) (w j) (w k) * (uh i ⬝ᵥ z) = ∑ i, d3 (w j) (w k) (w i) * (uh i ⬝ᵥ z) from Finset.sum_congr rfl fun i _ => by rw [d3_rot (w i)], K, zero_smul]
    have := congrArg₂ (· + ·) (congrArg₂ (· + ·) e3 e2) e1
    simp only [← Finset.sum_add_distrib, add_zero] at this
    rw [← this]; simp only [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul (d3 (w i) (w j) (w k)) _ z, dual3 (uh i), smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  refine (smul_eq_zero.1 T).resolve_left fun q => ?_
  obtain ⟨e, e1, e2⟩ := two_sign hn h (uh_edg hn)
  have : e * ∑ i, ∑ j, ∑ k, d3 (w i) (w j) (w k) * d3 (uh i) (uh j) (uh k) = 0 := by rw [q, mul_zero]
  simp only [Finset.mul_sum] at this
  have t1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => e1 i j k).1 this 0 (Finset.mem_univ _)
  have t2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Finset.sum_nonneg fun k _ => e1 0 j k).1 t1 1 (Finset.mem_univ _)
  have t3 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => e1 0 1 k).1 t2 2 (Finset.mem_univ _)
  exact e2.ne' t3

noncomputable def BB (hn : 3 ≤ n) {w : ZMod n → EV 3} (h : Edg w) : EV 3 ≃ₗ[ℝ] EV 3 := LinearEquiv.ofInjectiveEndo _ (Bm_inj hn h)
theorem BB_ap (hn : 3 ≤ n) {w : ZMod n → EV 3} (h : Edg w) (z) : BB hn h z = Bm w z := rfl

/-- the three columns of `B` -/
noncomputable def bv (w : ZMod n → EV 3) (a : Fin 3) : EV 3 := (n : ℝ)⁻¹ • ∑ k, uh k a • w k
/-- **the normal form**: the coordinates `q_k` -/
noncomputable def NF (F : ZMod n → Fin 2 → ℝ) (k : ZMod n) (i : Fin 2) : ℝ :=
  ![d3 (bv (fh F) 0) (fh F k) (bv (fh F) 2), d3 (bv (fh F) 0) (bv (fh F) 1) (fh F k)] i * (d3 (bv (fh F) 0) (bv (fh F) 1) (bv (fh F) 2))⁻¹

theorem Bm_col (w : ZMod n → EV 3) (z : EV 3) : Bm w z = z 0 • bv w 0 + z 1 • bv w 1 + z 2 • bv w 2 := by
  rw [Bm_ap]; unfold bv
  simp only [smul_comm (z _) (n : ℝ)⁻¹, ← smul_add]
  congr 1
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dot3, smul_smul, smul_smul, smul_smul, ← add_smul, ← add_smul]; congr 1; ring

theorem bv_ne (hn : 3 ≤ n) {w : ZMod n → EV 3} (h : Edg w) : d3 (bv w 0) (bv w 1) (bv w 2) ≠ 0 := by
  obtain ⟨D, D0, hD⟩ := d3_map (BB hn h)
  have e : ∀ a : Fin 3, BB hn h (Pi.single a 1) = bv w a := fun a => by
    rw [BB_ap, Bm_col]; fin_cases a <;> simp
  have := hD (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
  rw [e, e, e] at this
  rw [this]; refine mul_ne_zero D0 ?_
  rw [d3_eq]; simp

variable (hn : 3 ≤ n) {F F' : ZMod n → Fin 2 → ℝ} (h : Edg (fh F)) (h' : Edg (fh F'))
include hn h

theorem NF_fh (k : ZMod n) : BB hn h (fh (NF F) k) = fh F k := by
  have D0 := bv_ne hn h
  obtain ⟨C0, S0⟩ := cs_sum (n := n) hn
  have nn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  -- first coordinates
  have b0 : ∀ a : Fin 3, bv (fh F) a 0 = if a = 0 then 1 else 0 := fun a => by
    have e : bv (fh F) a 0 = (n : ℝ)⁻¹ * ∑ k : ZMod n, uh k a := by
      unfold bv; rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]; congr 1
      exact Finset.sum_congr rfl fun k _ => by show uh k a * 1 = _; rw [mul_one]
    rw [e]; fin_cases a
    · show (n : ℝ)⁻¹ * ∑ k : ZMod n, (1 : ℝ) = 1
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, inv_mul_cancel₀ nn]
    · show (n : ℝ)⁻¹ * ∑ k : ZMod n, cu k = 0; rw [C0, mul_zero]
    · show (n : ℝ)⁻¹ * ∑ k : ZMod n, su k = 0; rw [S0, mul_zero]
  have cm := cramer (bv (fh F) 0) (bv (fh F) 1) (bv (fh F) 2) (fh F k)
  have c0 := congrFun cm 0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b0] at c0
  norm_num at c0
  have f0 : fh F k 0 = 1 := rfl
  rw [f0, mul_one] at c0
  rw [BB_ap, Bm_col]
  show (1 : ℝ) • _ + NF F k 0 • _ + NF F k 1 • _ = _
  refine smul_right_injective _ D0 ?_
  show d3 _ _ _ • _ = d3 _ _ _ • _
  rw [cm, ← c0, smul_add, smul_add, one_smul, smul_smul, smul_smul]
  have e0 : NF F k 0 = d3 (bv (fh F) 0) (fh F k) (bv (fh F) 2) * (d3 (bv (fh F) 0) (bv (fh F) 1) (bv (fh F) 2))⁻¹ := rfl
  have e1 : NF F k 1 = d3 (bv (fh F) 0) (bv (fh F) 1) (fh F k) * (d3 (bv (fh F) 0) (bv (fh F) 1) (bv (fh F) 2))⁻¹ := rfl
  rw [e0, e1, mul_comm (d3 (bv (fh F) 0) (fh F k) _), mul_comm (d3 (bv (fh F) 0) (bv (fh F) 1) (fh F k)), mul_inv_cancel_left₀ D0, mul_inv_cancel_left₀ D0]

theorem NF_edg : Edg (fh (NF F)) := h.map (BB hn h).symm (fun _ => one_pos) fun k => by
  rw [one_smul, LinearEquiv.eq_symm_apply]; exact NF_fh hn h k

omit h in
theorem uh_T3 (d : DihedralGroup n) (k : ZMod n) (z : EV 3) : uh (dact n d k) ⬝ᵥ T3 d z = uh k ⬝ᵥ z := by
  rcases d with i | i
  · have c := cs_sq i
    rw [dact_r, dot3, dot3]
    show 1 * z 0 + cu (k + i) * (cu i * z 1 + -su i * z 2) + su (k + i) * (su i * z 1 + cu i * z 2) = 1 * z 0 + cu k * z 1 + su k * z 2
    rw [cu_add, su_add]; linear_combination (cu k * z 1 + su k * z 2) * c
  · have c := cs_sq i
    rw [dact_sr, dot3, dot3]
    show 1 * z 0 + cu (-k - i) * (cu i * z 1 + -su i * z 2) + su (-k - i) * (-su i * z 1 + -cu i * z 2) = 1 * z 0 + cu k * z 1 + su k * z 2
    rw [show -k - i = -(k + i) by ring, cu_neg, su_neg, cu_add, su_add]; linear_combination (cu k * z 1 + su k * z 2) * c

include h' in
/-- the symmetries of the names act on the normal forms by the fixed isometries -/
theorem NF_tr {d : DihedralGroup n} (A : EV 3 ≃ₗ[ℝ] EV 3) (hA : ∀ k, A (fh F k) = fh F' (dact n d k)) (k : ZMod n) : fh (NF F') (dact n d k) = T3 d (fh (NF F) k) := by
  have key : ∀ z, A (BB hn h z) = BB hn h' (T3 d z) := fun z => by
    rw [BB_ap, BB_ap, Bm_ap, Bm_ap, map_smul, map_sum]
    congr 1
    rw [← Equiv.sum_comp (dact n d) fun k => (uh k ⬝ᵥ T3 d z) • fh F' k]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, hA, uh_T3 hn]
  refine (BB hn h').injective ?_
  rw [NF_fh hn h', ← key, NF_fh hn h, hA]
end

end NamelessShapes.KeptExact
