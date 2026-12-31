/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointOnlyIf.Sphere
public import Library.FacetsJointOnlyIf.Tetrahedra

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Example 5: the joint frame map of the three tetrahedra over the 2-sphere is not null-homotopic.
Let b_(jv) = 1/(sigma . g_j(v)) > 0, C_j = sum_v b_(jv) g_j(v) = 4 c_j. Let (H_j) be a homotopy in W_3, H_0 = 1. The first columns of H_1, H_2 are not on the ray of e_0 and not on one common ray.
(a) Chart: st(v) = v'/(|v| - v_0), v' the last three coordinates, is defined off the ray of e_0, and st(v) = st(w) only if v, w are on one ray. So D = st(H_2) - st(H_1) has no zero on [0,1] x S^2, and it is constant at time 0.
(b) At time 1 let a, b be the first columns of A_1, A_2. The sum of c_j - p is 0, so a + b = - e_0; so a' = - b', and D(1, .) is a positive multiple of b'.
(c) For z in R^3 let y = lin z be the numbers with sum 0 with sum_i z_i (frame of F_0)_i = sum_v y_v b_(0v) g_0(v). For positive numbers β let Y(β, y) = sum_v y_v β_v (W q_v - X), W = sum β_v, X = sum β_v q_v. If Y = 0 and sum y = 0 then y = 0. So Y(1, lin D(t, u)), then Y((1 - s) + s b_0(u), lin D(1, u)) is a homotopy without a zero from a constant to Y(b_0(u), lin D(1, u)).
(d) This last vector Y has u . Y > 0: with w_j, h_j, t_j the coordinates 1, <u, x>, t of C_j and T_j = 4 w_j - t_j, N_j = w_0 h_j - w_j h_0, the relation c_2 - p = b_0 (c_0 - p) + sum_i b'_i f_i gives u . Y = pos (T_1 N_2 - T_2 N_1)/(T_1 + T_2), and T_1 = 4 w_1, 0 < T_2 < 4 w_2, N_2 > 0.6 w_0 w_2, N_1 < 0.4 w_0 w_1. So the segment from Y to u has no zero, and the identity of S^2 is null-homotopic. Contradiction.

Notes on the statements. `NullFrMN`, `OnlyIfM` unchanged; J = Fin 3, base facet 0 = F_0; face lists Set.univ (all subsets). No cited theorem.

=== STATEMENTS
* not_null, not_real : Example 5: the joint frame map of the three tetrahedra over the 2-sphere is not null-homotopic.
* rd_pos : Off the closed ray of e_0
-/

/-! # Facets joint only if: triple

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Js

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf unitInterval

/-! ## Three homotopies in a row -/
abbrev Pn : Type := {x : Fin 3 → ℝ // x ≠ 0}

def sec (H : I × Sph → Fin 3 → ℝ) (hH : Continuous H) (H0 : ∀ x, H x ≠ 0) (t : I) : C(Sph, Pn) := ⟨fun u => ⟨H (t, u), H0 _⟩, Continuous.subtype_mk (hH.comp (continuous_const.prodMk continuous_id)) _⟩

theorem sec_h (H : I × Sph → Fin 3 → ℝ) (hH : Continuous H) (H0 : ∀ x, H x ≠ 0) : (sec H hH H0 0).Homotopic (sec H hH H0 1) :=
  ⟨⟨⟨fun x => ⟨H x, H0 x⟩, Continuous.subtype_mk hH _⟩, fun _ => rfl, fun _ => rfl⟩⟩

theorem sph_not3 {H1 H2 H3 : I × Sph → Fin 3 → ℝ} (c1 : Continuous H1) (c2 : Continuous H2) (c3 : Continuous H3) (n1 : ∀ x, H1 x ≠ 0) (n2 : ∀ x, H2 x ≠ 0) (n3 : ∀ x, H3 x ≠ 0)
    {c : Fin 3 → ℝ} (e0 : ∀ u, H1 (0, u) = c) (e1 : ∀ u, H1 (1, u) = H2 (0, u)) (e2 : ∀ u, H2 (1, u) = H3 (0, u)) (e3 : ∀ u : Sph, H3 (1, u) = u.1) : False := by
  have h1 := sec_h H1 c1 n1
  have h2 := sec_h H2 c2 n2
  have h3 := sec_h H3 c3 n3
  rw [show sec H1 c1 n1 1 = sec H2 c2 n2 0 from ContinuousMap.ext fun u => Subtype.ext (e1 u)] at h1
  rw [show sec H2 c2 n2 1 = sec H3 c3 n3 0 from ContinuousMap.ext fun u => Subtype.ext (e2 u)] at h2
  obtain ⟨F⟩ := (h1.trans h2).trans h3
  refine sph_not (H := fun x => (F x).1) (continuous_subtype_val.comp F.continuous) (fun x => (F x).2) (c := c) (fun u => ?_) fun u => ?_
  · have := F.apply_zero u; show (F (0, u)).1 = c; rw [this]; exact e0 u
  · have := F.apply_one u; show (F (1, u)).1 = u.1; rw [this]; exact e3 u

/-! ## The chart -/
noncomputable def rd (v : Fin 4 → ℝ) : ℝ := Real.sqrt (v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3) - v 0

noncomputable def st (v : Fin 4 → ℝ) : Fin 3 → ℝ := (rd v)⁻¹ • fun i => v i.succ

theorem rd_sq (v : Fin 4 → ℝ) : rd v * (rd v + 2 * v 0) = v 1 * v 1 + v 2 * v 2 + v 3 * v 3 := by
  have := Real.mul_self_sqrt (show 0 ≤ v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2), mul_self_nonneg (v 3)])
  unfold rd; linear_combination this

/-- off the closed ray of e_0 -/
theorem rd_pos {v : Fin 4 → ℝ} (v0 : v ≠ 0) (h : ∀ t : ℝ, 0 < t → v ≠ t • ![1, 0, 0, 0]) : 0 < rd v := by
  have s := Real.mul_self_sqrt (show 0 ≤ v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2), mul_self_nonneg (v 3)])
  have s0 := Real.sqrt_nonneg (v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3)
  by_contra q
  unfold rd at q
  set r := Real.sqrt (v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3)
  have q' : r ≤ v 0 := by linarith
  have a1 := mul_self_nonneg (v 1); have a2 := mul_self_nonneg (v 2); have a3 := mul_self_nonneg (v 3)
  have le : r * r ≤ v 0 * v 0 := mul_self_le_mul_self s0 q'
  have z1 : v 1 = 0 := mul_self_eq_zero.1 (by linarith)
  have z2 : v 2 = 0 := mul_self_eq_zero.1 (by linarith)
  have z3 : v 3 = 0 := mul_self_eq_zero.1 (by linarith)
  rcases (s0.trans q').lt_or_eq with p | p
  · refine h (v 0) p (funext fun i => ?_)
    fin_cases i <;> simp [z1, z2, z3]
  · refine v0 (funext fun i => ?_)
    fin_cases i
    exacts [p.symm, z1, z2, z3]

theorem st_inj {v w : Fin 4 → ℝ} (hv : 0 < rd v) (hw : 0 < rd w) (h : st v = st w) : ∃ t : ℝ, 0 < t ∧ v = t • w := by
  have e : ∀ i : Fin 3, v i.succ = rd v / rd w * w i.succ := fun i => by
    have := congrFun h i
    simp only [st, Pi.smul_apply, smul_eq_mul] at this
    have hv' := hv.ne'; have hw' := hw.ne'
    field_simp at this ⊢; linarith
  have e1 : v 1 = rd v / rd w * w 1 := e 0
  have e2 : v 2 = rd v / rd w * w 2 := e 1
  have e3 : v 3 = rd v / rd w * w 3 := e 2
  refine ⟨rd v / rd w, div_pos hv hw, funext fun i => ?_⟩
  have a := rd_sq v; have b := rd_sq w
  have k : rd v / rd w * rd w = rd v := div_mul_cancel₀ _ hw.ne'
  set k0 := rd v / rd w
  have e0 : v 0 = k0 * w 0 := by
    rw [e1, e2, e3] at a
    have : rd v * (2 * (v 0 - k0 * w 0)) = 0 := by
      rw [← k]; rw [← k] at a; linear_combination a - k0 * k0 * b
    have := (mul_eq_zero.1 this).resolve_left hv.ne'
    linarith
  fin_cases i
  exacts [e0, e1, e2, e3]

theorem st_c {X : Type} [TopologicalSpace X] {f : X → Fin 4 → ℝ} (hf : Continuous f) (h : ∀ x, 0 < rd (f x)) : Continuous fun x => st (f x) := by
  have r : Continuous fun x => rd (f x) := by unfold rd; fun_prop
  exact (r.inv₀ fun x => (h x).ne').smul (by fun_prop)

/-! ## The frame of the first tetrahedron -/
/-- the numbers y_v with sum 0 of a vector z in the frame of the corner a; b, c, d -/
def lin (a b c d : Fin 4) (z : Fin 3 → ℝ) (v : Fin 4) : ℝ := z 0 * (if v = b then 1 else 0) + z 1 * (if v = c then 1 else 0) + z 2 * (if v = d then 1 else 0) - (z 0 + z 1 + z 2) * (if v = a then 1 else 0)

theorem lin_sum (a b c d : Fin 4) (z : Fin 3 → ℝ) : ∑ v, lin a b c d z v = 0 := by
  simp only [lin, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true]; ring

theorem lin_ne {a b c d : Fin 4} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) {z : Fin 3 → ℝ} (h : lin a b c d z = 0) : z = 0 := by
  have h1 := congrFun h b; have h2 := congrFun h c; have h3 := congrFun h d
  simp [lin, ab.symm, bc, bd] at h1
  simp [lin, ac.symm, bc.symm, cd] at h2
  simp [lin, ad.symm, bd.symm, cd.symm] at h3
  funext i; fin_cases i
  exacts [h1, h2, h3]

theorem frm_lin (l : EV 5) (g : Fin 4 → EV 5) (a b c d : Fin 4) (z : Fin 3 → ℝ) : ∑ i, z i • PT4.Jl.frm l g a b c d i = ∑ v, (lin a b c d z v * (l ⬝ᵥ g v)⁻¹) • g v := by
  have e : ∀ v, (lin a b c d z v * (l ⬝ᵥ g v)⁻¹) • g v = (if v = b then z 0 • nr l g v else 0) + (if v = c then z 1 • nr l g v else 0) + (if v = d then z 2 • nr l g v else 0) - (if v = a then (z 0 + z 1 + z 2) • nr l g v else 0) := fun v => by
    rw [mul_smul]; show lin a b c d z v • nr l g v = _
    simp only [lin, sub_smul, add_smul]
    split_ifs <;> simp [add_smul]
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.sum_univ_three]
  simp only [PT4.Jl.frm, cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons, cons_val, smul_sub, add_smul]
  abel

theorem lin_add (a b c d : Fin 4) (z z' : Fin 3 → ℝ) (v : Fin 4) : lin a b c d (z + z') v = lin a b c d z v + lin a b c d z' v := by simp only [lin, Pi.add_apply]; ring

theorem lin_smul (a b c d : Fin 4) (k : ℝ) (z : Fin 3 → ℝ) (v : Fin 4) : lin a b c d (k • z) v = k * lin a b c d z v := by simp only [lin, Pi.smul_apply, smul_eq_mul]; ring

theorem four {X Y S : EV 5} {k : ℝ} (h : (4 : ℝ)⁻¹ • X = (4 : ℝ)⁻¹ • (k • Y) + S) : X = k • Y + (4 : ℝ) • S := by
  have := congrArg (fun z : EV 5 => (4 : ℝ) • z) h
  rwa [smul_inv_smul₀ (by norm_num), smul_add, smul_inv_smul₀ (by norm_num)] at this

/-- the vector Y(β, y) -/
def Yv (β y : Fin 4 → ℝ) (i : Fin 3) : ℝ := (∑ v, β v) * (∑ v, y v * β v * q4 v i) - (∑ v, y v * β v) * ∑ v, β v * q4 v i

theorem Yv_ne {β y : Fin 4 → ℝ} (hβ : ∀ v, 0 < β v) (hy : ∑ v, y v = 0) (h : Yv β y = 0) : y = 0 := by
  have W : 0 < ∑ v, β v := Finset.sum_pos (fun v _ => hβ v) Finset.univ_nonempty
  have e : (fun v => (∑ v, β v) * (y v * β v) - (∑ v, y v * β v) * β v) = 0 := by
    refine q4_li ?_ fun i => ?_
    · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    · have := congrFun h i
      simp only [Yv, Pi.zero_apply] at this
      rw [← this, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
  have e1 : ∀ v, (∑ v, β v) * y v = ∑ v, y v * β v := fun v => by
    have := congrFun e v
    have q : β v * ((∑ v, β v) * y v - ∑ v, y v * β v) = 0 := by simp only [Pi.zero_apply] at this; linear_combination this
    linarith [(mul_eq_zero.1 q).resolve_left (hβ v).ne']
  have s : (∑ v, β v) * ∑ v, y v = 4 * ∑ v, y v * β v := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun v _ => e1 v]; simp
  rw [hy, mul_zero] at s
  funext v
  have := e1 v
  exact (mul_eq_zero.1 (this.trans (by linarith))).resolve_left W.ne'

theorem Yv_c {X : Type} [TopologicalSpace X] {β y : X → Fin 4 → ℝ} (hβ : Continuous β) (hy : Continuous y) : Continuous fun x => Yv (β x) (y x) := by
  refine continuous_pi fun i => ?_
  unfold Yv; fun_prop

theorem lin_c {X : Type} [TopologicalSpace X] (a b c d : Fin 4) {z : X → Fin 3 → ℝ} (hz : Continuous z) : Continuous fun x => lin a b c d (z x) := by
  refine continuous_pi fun i => ?_
  unfold lin; fun_prop

/-! ## The sign -/
/-- the sum of the vertices of the facet j with the weights β -/
noncomputable def Cs (u : Fin 3 → ℝ) (β : Fin 3 → Fin 4 → ℝ) (j : Fin 3) : EV 5 := ∑ v, β j v • g3 u j v

def hx (u : Fin 3 → ℝ) (z : EV 5) : ℝ := u 0 * z 1 + u 1 * z 2 + u 2 * z 3

theorem sum_uq {u : Fin 3 → ℝ} (h : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1) {β : Fin 4 → ℝ} (hβ : ∀ v, 0 < β v) : 0 < ∑ v, β v ∧ -2 * ∑ v, β v < ∑ v, β v * uq u v ∧ ∑ v, β v * uq u v < 2 * ∑ v, β v := by
  refine ⟨Finset.sum_pos (fun v _ => hβ v) Finset.univ_nonempty, ?_, ?_⟩
  · rw [Finset.mul_sum]; exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ => by nlinarith [hβ v, (uq_bd h v).1]
  · rw [Finset.mul_sum]; exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ => by nlinarith [hβ v, (uq_bd h v).2]

theorem arith {W0 W1 W2 p0 p1 p2 : ℝ} (w0 : 0 < W0) (w1 : 0 < W1) (w2 : 0 < W2) (n0 : p0 < 2 * W0) (m0 : -2 * W0 < p0) (n1 : p1 < 2 * W1) (m2 : -2 * W2 < p2) (T2 : 0 < 3 * W2 - p2 / 5) (T2' : 3 * W2 - p2 / 5 < 4 * W2) :
    0 < 4 * W1 * (W0 * (W2 + p2 / 10) - W2 * (p0 / 10)) - (3 * W2 - p2 / 5) * (W0 * (p1 / 10) - W1 * (p0 / 10)) := by
  have N2 : 3 / 5 * (W0 * W2) < W0 * (W2 + p2 / 10) - W2 * (p0 / 10) := by
    have a := mul_pos w0 (show 0 < 2 * W2 + p2 by linarith); have b := mul_pos w2 (show 0 < 2 * W0 - p0 by linarith); linarith
  have N1 : W0 * (p1 / 10) - W1 * (p0 / 10) < 2 / 5 * (W0 * W1) := by
    have a := mul_pos w0 (show 0 < 2 * W1 - p1 by linarith); have b := mul_pos w1 (show 0 < 2 * W0 + p0 by linarith); linarith
  have A := mul_lt_mul_of_pos_left N2 (show 0 < 4 * W1 by linarith)
  have B := mul_lt_mul_of_pos_left N1 T2
  have C := mul_lt_mul_of_pos_right T2' (show 0 < 2 / 5 * (W0 * W1) by positivity)
  have G : 0 < W0 * W1 * W2 := by positivity
  linarith

set_option maxHeartbeats 1000000 in
theorem sign {u : Fin 3 → ℝ} (h : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1) {β : Fin 3 → Fin 4 → ℝ} (hβ : ∀ j v, 0 < β j v) {b0 : ℝ} {y : Fin 4 → ℝ}
    (e : Cs u β 2 - (3 : ℝ)⁻¹ • (Cs u β 0 + Cs u β 1 + Cs u β 2) = b0 • (Cs u β 0 - (3 : ℝ)⁻¹ • (Cs u β 0 + Cs u β 1 + Cs u β 2)) + ∑ v, (y v * β 0 v) • g3 u 0 v) :
    0 < u 0 * Yv (β 0) y 0 + u 1 * Yv (β 0) y 1 + u 2 * Yv (β 0) y 2 := by
  obtain ⟨w0, m0, n0⟩ := sum_uq h (hβ 0)
  obtain ⟨w1, m1, n1⟩ := sum_uq h (hβ 1)
  obtain ⟨w2, m2, n2⟩ := sum_uq h (hβ 2)
  have a0 : Cs u β 0 0 = ∑ v, β 0 v := by simp [Cs, g3]
  have a1 : Cs u β 1 0 = ∑ v, β 1 v := by simp [Cs, g3]
  have a2 : Cs u β 2 0 = ∑ v, β 2 v := by simp [Cs, g3]
  have t0 : Cs u β 0 4 = 4 * ∑ v, β 0 v := by simp [Cs, g3, Finset.mul_sum, mul_comm]
  have t1 : Cs u β 1 4 = 0 := by simp [Cs, g3]
  have t2 : Cs u β 2 4 = (∑ v, β 2 v) + (∑ v, β 2 v * uq u v) / 5 := by simp [Cs, g3, Fin.sum_univ_four]; ring
  have h0 : hx u (Cs u β 0) = (∑ v, β 0 v * uq u v) / 10 := by simp [hx, Cs, g3, Fin.sum_univ_four, uq]; ring
  have h1 : hx u (Cs u β 1) = (∑ v, β 1 v * uq u v) / 10 := by simp [hx, Cs, g3, Fin.sum_univ_four, uq]; ring
  have h2 : hx u (Cs u β 2) = (∑ v, β 2 v) + (∑ v, β 2 v * uq u v) / 10 := by
    simp [hx, Cs, g3, Fin.sum_univ_four, uq]; linear_combination (β 2 0 + β 2 1 + β 2 2 + β 2 3) * h
  have s0 : (∑ v, (y v * β 0 v) • g3 u 0 v) 0 = ∑ v, y v * β 0 v := by simp [g3]
  have s4 : (∑ v, (y v * β 0 v) • g3 u 0 v) 4 = 4 * ∑ v, y v * β 0 v := by simp [g3, Finset.mul_sum, mul_comm]
  have sh : hx u (∑ v, (y v * β 0 v) • g3 u 0 v) = (u 0 * (∑ v, y v * β 0 v * q4 v 0) + u 1 * (∑ v, y v * β 0 v * q4 v 1) + u 2 * ∑ v, y v * β 0 v * q4 v 2) / 10 := by
    simp [hx, g3, Fin.sum_univ_four]; ring
  have q0 : ∑ v, β 0 v * uq u v = u 0 * (∑ v, β 0 v * q4 v 0) + u 1 * (∑ v, β 0 v * q4 v 1) + u 2 * ∑ v, β 0 v * q4 v 2 := by simp [Fin.sum_univ_four, uq]; ring
  have E0 := congrFun e 0
  have E4 := congrFun e 4
  have Eh := congrArg (hx u) e
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, s0, s4, a0, a1, a2, t0, t1, t2] at E0 E4
  have lx : ∀ z z' : EV 5, hx u (z + z') = hx u z + hx u z' := fun z z' => by simp [hx]; ring
  have lm : ∀ z z' : EV 5, hx u (z - z') = hx u z - hx u z' := fun z z' => by simp [hx]; ring
  have ls : ∀ (k : ℝ) (z : EV 5), hx u (k • z) = k * hx u z := fun k z => by simp [hx]; ring
  rw [lx, lm, ls, ls, lm, ls, lx, lx, sh, h0, h1, h2] at Eh
  have goal : u 0 * Yv (β 0) y 0 + u 1 * Yv (β 0) y 1 + u 2 * Yv (β 0) y 2 = (∑ v, β 0 v) * (u 0 * (∑ v, y v * β 0 v * q4 v 0) + u 1 * (∑ v, y v * β 0 v * q4 v 1) + u 2 * ∑ v, y v * β 0 v * q4 v 2) - (∑ v, y v * β 0 v) * ∑ v, β 0 v * uq u v := by
    rw [q0]; unfold Yv; ring
  rw [goal]
  generalize (u 0 * (∑ v, y v * β 0 v * q4 v 0) + u 1 * (∑ v, y v * β 0 v * q4 v 1) + u 2 * ∑ v, y v * β 0 v * q4 v 2) = xS at *
  generalize (∑ v, y v * β 0 v) = wS at *
  generalize (∑ v, β 0 v * uq u v) = p0 at *
  generalize (∑ v, β 1 v * uq u v) = p1 at *
  generalize (∑ v, β 2 v * uq u v) = p2 at *
  generalize (∑ v, β 0 v) = W0 at *
  generalize (∑ v, β 1 v) = W1 at *
  generalize (∑ v, β 2 v) = W2 at *
  -- T1 = 4 W1, T2 = 3 W2 - p2/5
  have T2 : 0 < 3 * W2 - p2 / 5 := by linarith
  have T2' : 3 * W2 - p2 / 5 < 4 * W2 := by linarith
  have k : (4 * W1 + (3 * W2 - p2 / 5)) * (W0 * xS - wS * p0) = 10 * (4 * W1 * (W0 * (W2 + p2 / 10) - W2 * (p0 / 10)) - (3 * W2 - p2 / 5) * (W0 * (p1 / 10) - W1 * (p0 / 10))) := by
    have eb : 3 * (3 * W2 - p2 / 5) = (1 - b0) * (4 * W1 + (3 * W2 - p2 / 5)) := by linear_combination 12 * E0 - 3 * E4
    linear_combination (-10 * (4 * W1 + (3 * W2 - p2 / 5)) * W0) * Eh + ((4 * W1 + (3 * W2 - p2 / 5)) * p0) * E0 + (W0 * (p1 / 10 + W2 + p2 / 10) - p0 / 10 * (W1 + W2)) * (10 / 3) * eb
  have r := arith w0 w1 w2 n0 m0 n1 m2 T2 T2'
  have : 0 < (4 * W1 + (3 * W2 - p2 / 5)) * (W0 * xS - wS * p0) := by rw [k]; linarith
  exact pos_of_mul_pos_right this (by linarith)

/-! ## The theorem -/
set_option maxHeartbeats 1000000 in
/-- **THE JOINT FRAME MAP OF THE THREE TETRAHEDRA OVER S^2 IS NOT NULL-HOMOTOPIC**, for any forms and corners -/
theorem not_null : ¬ NullFrMN (S := Basic Esp ∅) (0 : Fin 3) (fun _ => (Set.univ : Set (Set (Fin 4)))) fun y => g3 y.1 := by
  rintro ⟨l, a, b, c, d, B, B', A, lc, P, C, R, K, H, Hc, Hd, H1, Hr, H0, HA⟩
  let φ : Sph → Basic Esp ∅ := fun u => ⟨u.1, mem_sp.2 u.2⟩
  have cφ : Continuous φ := Continuous.subtype_mk continuous_subtype_val _
  -- the first columns
  let co : Fin 3 → I × Sph → Fin 4 → ℝ := fun j x i => H j (x.1, φ x.2) i 0
  have cc : ∀ j, Continuous (co j) := fun j => continuous_pi fun i => (Hc j i 0).comp (continuous_fst.prodMk (cφ.comp continuous_snd))
  have c0 : ∀ x, co 0 x = ![1, 0, 0, 0] := fun x => by
    funext i; show H 0 _ i 0 = _; rw [H1]; fin_cases i
    exacts [one_apply_eq _, one_apply_ne (by decide), one_apply_ne (by decide), one_apply_ne (by decide)]
  have cn : ∀ j x, co j x ≠ 0 := fun j x q => Hd j (x.1, φ x.2) (det_eq_zero_of_column_eq_zero 0 fun i => congrFun q i)
  have rp : ∀ j x, j ≠ 0 → 0 < rd (co j x) := fun j x hj => rd_pos (cn j x) fun t ht q => Hr (x.1, φ x.2) j 0 hj t ht (by rw [← c0 x] at q; exact q)
  let D : I × Sph → Fin 3 → ℝ := fun x => st (co 2 x) - st (co 1 x)
  have cD : Continuous D := (st_c (cc 2) fun x => rp 2 x (by decide)).sub (st_c (cc 1) fun x => rp 1 x (by decide))
  have D0 : ∀ x, D x ≠ 0 := fun x q => by
    obtain ⟨t, ht, e⟩ := st_inj (rp 2 x (by decide)) (rp 1 x (by decide)) (sub_eq_zero.1 q)
    exact Hr (x.1, φ x.2) 2 1 (by decide) t ht e
  -- the weights
  let σ' : Sph → EV 5 := fun u => sgm fun j => l j (φ u)
  let β : Sph → Fin 3 → Fin 4 → ℝ := fun u j v => (σ' u ⬝ᵥ g3 u.1 j v)⁻¹
  have sp : ∀ u j v, 0 < σ' u ⬝ᵥ g3 u.1 j v := fun u j v => by
    show 0 < (∑ i, l i (φ u)) ⬝ᵥ g3 u.1 j v
    rw [sum_dotProduct]
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, i ≠ j := by fin_cases j; exacts [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
    refine Finset.sum_pos' (fun k _ => ?_) ⟨i, Finset.mem_univ _, (P (φ u)).p _ _ hi _⟩
    by_cases q : k = j
    · subst q; exact ((P (φ u)).z _ _).ge
    · exact ((P (φ u)).p _ _ q _).le
  have βp : ∀ u j v, 0 < β u j v := fun u j v => inv_pos.2 (sp u j v)
  have cg : ∀ v, Continuous fun u : Sph => g3 u.1 0 v := fun v => by
    have : (fun u : Sph => g3 u.1 0 v) = fun _ => g3 0 0 v := funext fun u => by simp [g3]
    rw [this]; exact continuous_const
  have cσ : Continuous σ' := by
    refine continuous_pi fun i => ?_
    have : (fun u => σ' u i) = fun u => ∑ j, l j (φ u) i := funext fun u => by simp [σ', sgm, Finset.sum_apply]
    rw [this]; exact continuous_finsetSum _ fun j _ => (lc j i).comp cφ
  have cβ : Continuous fun u => β u 0 := continuous_pi fun v => Continuous.inv₀ (by simp only [dotProduct]; exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp cσ).mul ((continuous_apply i).comp (cg v))) fun u => (sp u 0 v).ne'
  -- the relation at time 1
  have ct : ∀ u j, ctr (fun j => l j (φ u)) (g3 u.1) j = (4 : ℝ)⁻¹ • Cs u.1 (β u) j := fun u j => by
    simp only [ctr, Fintype.card_fin]; rfl
  have pe : ∀ u, pM (fun j => l j (φ u)) (g3 u.1) = (4 : ℝ)⁻¹ • ((3 : ℝ)⁻¹ • (Cs u.1 (β u) 0 + Cs u.1 (β u) 1 + Cs u.1 (β u) 2)) := fun u => by
    simp only [pM, Fintype.card_fin, Fin.sum_univ_three, ct]; rw [← smul_add, ← smul_add, smul_comm]; rfl
  let tl : Fin 3 → Sph → Fin 3 → ℝ := fun j u i => A j (φ u) i.succ 0
  have rel : ∀ u j, Cs u.1 (β u) j - (3 : ℝ)⁻¹ • (Cs u.1 (β u) 0 + Cs u.1 (β u) 1 + Cs u.1 (β u) 2) = A j (φ u) 0 0 • (Cs u.1 (β u) 0 - (3 : ℝ)⁻¹ • (Cs u.1 (β u) 0 + Cs u.1 (β u) 1 + Cs u.1 (β u) 2)) + ∑ v, (lin (a 0) (b 0) (c 0) (d 0) ((4 : ℝ) • tl j u) v * β u 0 v) • g3 u.1 0 v := fun u j => by
    have r := R (φ u) j 0
    rw [Fin.sum_univ_succ] at r
    have r : ctr (fun j => l j (φ u)) (g3 u.1) j - pM (fun j => l j (φ u)) (g3 u.1) = A j (φ u) 0 0 • (ctr (fun j => l j (φ u)) (g3 u.1) 0 - pM (fun j => l j (φ u)) (g3 u.1)) + ∑ i, tl j u i • PT4.Jl.frm (σ' u) (g3 u.1 0) (a 0) (b 0) (c 0) (d 0) i := r
    rw [ct, ct, pe, ← smul_sub, ← smul_sub, smul_comm (A j (φ u) 0 0)] at r
    refine (four r).trans (congrArg₂ _ rfl ?_)
    refine Eq.trans ?_ (frm_lin (σ' u) (g3 u.1 0) (a 0) (b 0) (c 0) (d 0) ((4 : ℝ) • tl j u))
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]; rfl
  have C0 := C 0
  have ln : ∀ z, lin (a 0) (b 0) (c 0) (d 0) z = 0 → z = 0 := fun z => lin_ne C0.eb.1.symm C0.ec.1.symm C0.ed.1.symm C0.bc C0.bd C0.cd
  have opp : ∀ u, tl 1 u = - tl 2 u := fun u => by
    have r1 := rel u 1; have r2 := rel u 2
    set Z := (3 : ℝ)⁻¹ • (Cs u.1 (β u) 0 + Cs u.1 (β u) 1 + Cs u.1 (β u) 2) with hZ
    have s3 : Cs u.1 (β u) 0 - Z + (Cs u.1 (β u) 1 - Z) + (Cs u.1 (β u) 2 - Z) = 0 := by rw [hZ]; module
    rw [r1, r2] at s3
    have la : ∀ v, lin (a 0) (b 0) (c 0) (d 0) ((4 : ℝ) • tl 1 u) v + lin (a 0) (b 0) (c 0) (d 0) ((4 : ℝ) • tl 2 u) v = lin (a 0) (b 0) (c 0) (d 0) ((4 : ℝ) • (tl 1 u + tl 2 u)) v := fun v => by rw [smul_add]; exact (lin_add _ _ _ _ _ _ v).symm
    have s4 : (1 + A 1 (φ u) 0 0 + A 2 (φ u) 0 0) • (Cs u.1 (β u) 0 - Z) + ∑ v, (lin (a 0) (b 0) (c 0) (d 0) ((4 : ℝ) • (tl 1 u + tl 2 u)) v * β u 0 v) • g3 u.1 0 v = 0 := by
      rw [← s3]; simp only [← la, add_mul, add_smul, Finset.sum_add_distrib, one_smul]; abel
    have z0 := fun v => (P (φ u)).z 0 v
    have k1 : l 0 (φ u) ⬝ᵥ ∑ v, (lin (a 0) (b 0) (c 0) (d 0) ((4 : ℝ) • (tl 1 u + tl 2 u)) v * β u 0 v) • g3 u.1 0 v = 0 := by
      rw [dotProduct_sum]; exact Finset.sum_eq_zero fun v _ => by rw [dotProduct_smul]; erw [z0 v]; exact smul_zero _
    have kC : ∀ j, l 0 (φ u) ⬝ᵥ Cs u.1 (β u) j = ∑ v, β u j v * (l 0 (φ u) ⬝ᵥ g3 u.1 j v) := fun j => by simp only [Cs, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    have k0 : l 0 (φ u) ⬝ᵥ Cs u.1 (β u) 0 = 0 := by rw [kC]; exact Finset.sum_eq_zero fun v _ => by erw [z0 v]; exact mul_zero _
    have kp : ∀ j : Fin 3, 0 ≠ j → 0 < l 0 (φ u) ⬝ᵥ Cs u.1 (β u) j := fun j hj => by rw [kC]; exact Finset.sum_pos (fun v _ => mul_pos (βp u j v) ((P (φ u)).p 0 j hj v)) Finset.univ_nonempty
    have k2 := congrArg (fun z => l 0 (φ u) ⬝ᵥ z) s4
    simp only [dotProduct_add, dotProduct_smul, dotProduct_sub, k1, k0, hZ, smul_eq_mul, dotProduct_zero] at k2
    have p1 := kp 1 (by decide); have p2 := kp 2 (by decide)
    have k3 : 1 + A 1 (φ u) 0 0 + A 2 (φ u) 0 0 = 0 := by
      have : (1 + A 1 (φ u) 0 0 + A 2 (φ u) 0 0) * (l 0 (φ u) ⬝ᵥ Cs u.1 (β u) 1 + l 0 (φ u) ⬝ᵥ Cs u.1 (β u) 2) = 0 := by linear_combination -3 * k2
      exact (mul_eq_zero.1 this).resolve_right (by linarith)
    rw [k3, zero_smul, zero_add] at s4
    have s5 := Fintype.linearIndependent_iff.1 (g3_li u.1 0) _ s4
    have s6 := ln _ (funext fun v => (mul_eq_zero.1 (s5 v)).resolve_right (βp u 0 v).ne')
    exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 s6).resolve_left (by norm_num))
  -- D at time 1 is a positive multiple of the tail of the column of A 2
  have De : ∀ u, ∃ k : ℝ, 0 < k ∧ D (1, u) = k • ((4 : ℝ) • tl 2 u) := fun u => by
    have r2 := inv_pos.2 (rp 2 (1, u) (by decide)); have r1 := inv_pos.2 (rp 1 (1, u) (by decide))
    refine ⟨((rd (co 2 (1, u)))⁻¹ + (rd (co 1 (1, u)))⁻¹) / 4, by positivity, funext fun i => ?_⟩
    have o := congrFun (opp u) i
    have e2 : co 2 (1, u) i.succ = tl 2 u i := by show H 2 (1, φ u) _ _ = _; rw [HA]
    have e1 : co 1 (1, u) i.succ = tl 1 u i := by show H 1 (1, φ u) _ _ = _; rw [HA]
    show (rd (co 2 (1, u)))⁻¹ * co 2 (1, u) i.succ - (rd (co 1 (1, u)))⁻¹ * co 1 (1, u) i.succ = _
    rw [e2, e1, o]; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
  let Ln := lin (a 0) (b 0) (c 0) (d 0)
  have pos : ∀ u : Sph, 0 < u.1 0 * Yv (β u 0) (Ln (D (1, u))) 0 + u.1 1 * Yv (β u 0) (Ln (D (1, u))) 1 + u.1 2 * Yv (β u 0) (Ln (D (1, u))) 2 := fun u => by
    obtain ⟨k, k0, e⟩ := De u
    have s := mul_pos k0 (sign u.2 (βp u) (rel u 2))
    have hl : Ln (D (1, u)) = fun v => k * Ln ((4 : ℝ) • tl 2 u) v := funext fun v => by rw [e]; exact lin_smul _ _ _ _ _ _ v
    have hY : ∀ i, Yv (β u 0) (Ln (D (1, u))) i = k * Yv (β u 0) (Ln ((4 : ℝ) • tl 2 u)) i := fun i => by rw [hl]; simp only [Yv, mul_assoc, ← Finset.mul_sum]; ring
    rw [hY, hY, hY]; refine lt_of_lt_of_eq s ?_; ring
  refine sph_not3 (H1 := fun x => Yv (fun _ => 1) (Ln (D x))) (H2 := fun x => Yv (fun v => (1 - (x.1 : ℝ)) + x.1 * β x.2 0 v) (Ln (D (1, x.2)))) (H3 := fun x i => (1 - (x.1 : ℝ)) * Yv (β x.2 0) (Ln (D (1, x.2))) i + x.1 * x.2.1 i)
    (c := Yv (fun _ => 1) (Ln (st (fun i => K 2 i 0) - st (fun i => K 1 i 0)))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Yv_c continuous_const (lin_c _ _ _ _ cD)
  · refine Yv_c (continuous_pi fun v => ?_) (lin_c _ _ _ _ (cD.comp (continuous_const.prodMk continuous_snd)))
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add ((continuous_subtype_val.comp continuous_fst).mul ((continuous_apply v).comp (cβ.comp continuous_snd)))
  · refine continuous_pi fun i => ?_
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul ((continuous_apply i).comp ((Yv_c cβ (lin_c _ _ _ _ (cD.comp (continuous_const.prodMk continuous_id)))).comp continuous_snd))).add ((continuous_subtype_val.comp continuous_fst).mul ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))
  · exact fun x q => D0 x (ln _ (Yv_ne (fun _ => one_pos) (lin_sum _ _ _ _ _) q))
  · refine fun x q => D0 _ (ln _ (Yv_ne (fun v => ?_) (lin_sum _ _ _ _ _) q))
    have := βp x.2 0 v
    rcases x.1.2.1.eq_or_lt with h | h
    · rw [← h]; norm_num
    · have := mul_pos h this; linarith [x.1.2.2]
  · intro x q
    have q0 := congrFun q 0; have q1 := congrFun q 1; have q2 := congrFun q 2
    simp only [Pi.zero_apply] at q0 q1 q2
    have s := pos x.2; have n := x.2.2
    set Y := Yv (β x.2 0) (Ln (D (1, x.2)))
    have z : (1 - (x.1 : ℝ)) * (x.2.1 0 * Y 0 + x.2.1 1 * Y 1 + x.2.1 2 * Y 2) + x.1 = 0 := by linear_combination x.2.1 0 * q0 + x.2.1 1 * q1 + x.2.1 2 * q2 - (x.1 : ℝ) * n
    rcases x.1.2.2.eq_or_lt with h | h
    · rw [h] at z; norm_num at z
    · have := mul_pos (sub_pos.2 h) s; linarith [x.1.2.1]
  · intro u
    have : D (0, u) = st (fun i => K 2 i 0) - st (fun i => K 1 i 0) := by
      show st (fun i => H 2 (0, φ u) i 0) - st (fun i => H 1 (0, φ u) i 0) = _; rw [H0, H0]
    simp only [this]
  · intro u; congr 1; funext v; simp
  · intro u; funext i; simp
  · intro u; funext i; simp

/-- **EXAMPLE 5 IS NOT REALIZED**, from the half "only if" of Theorem 2 -/
theorem not_real (T : OnlyIfM) : ¬ RealizedM Esp ∅ (fun _ => (Set.univ : Set (Set (Fin 4)))) fun y => g3 y.1 := fun h =>
  not_null (nullFrMG_N (T (Fin 3) Esp ∅ sp_ne (Fin 3) 0 (fun _ => Fin 4) (fun _ => Set.univ) (fun y => g3 y.1) (by simp) ex_reg (fun y => g3_fac y.1) ex_sys h))

end PT4.Js
