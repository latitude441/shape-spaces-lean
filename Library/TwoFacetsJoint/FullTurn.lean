/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.OnlyIf
public import Library.TwoFacetsJoint.Shear
public import Library.TwoFacetsJoint.TurnLoop

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Two tetrahedra with one full turn: not realized over the circle, realized over the half circle.
The two hyperplanes are x0 = 0 and x1 = 0, so l1 = μ x1, l2 = λ x0, μ, λ > 0. For any corners the frame map is M = (μ/λ) B^-1 R(u, w) B', with constant invertible B, B' (differences of the vertices of tg) and the rotation R(u, w). If M is null-homotopic, so is (μ/λ) R = B M B'^-1, and its Gram-Schmidt part, which is R(u, w), against `circle_not`. For u > 0 the matrices with (1 - t) + t u, t w in the place of u, w have the determinant ((1 - t) + t u)^2 + t^2 w^2 > 0 and join 1 to R(u, w).

Notes on the statements. `RealizedF`, `NullFrN`, `IsSys` unchanged. `FacetNull` is a hypothesis of `turn_not_realized` only.

=== STATEMENTS
* turn_sys, turn_not, turn_not_realized, half_realized : Two tetrahedra with one full turn: not realized over the circle, realized over the half circle.
* rg_rot : The Gram-Schmidt part of a positive multiple of the rotation is the rotation
-/

/-! # Two facets joint: full turn

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jf

open PT4.Jc

open PT4.Dm PT4.Fp PT4.Jl unitInterval

/-- the circle -/
noncomputable abbrev Eci : Finset (MvPolynomial (Fin 2) ℚ) := {MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1}

/-- u > 0 -/
noncomputable abbrev Hci : Finset (MvPolynomial (Fin 2) ℚ) := {MvPolynomial.X 0}

theorem mem_ci {H : Finset (MvPolynomial (Fin 2) ℚ)} {y : Fin 2 → ℝ} (h : y ∈ Basic Eci H) : y 0 * y 0 + y 1 * y 1 = 1 := by
  have := h.1 _ (Finset.mem_singleton_self _)
  simp [ev] at this; linear_combination this

theorem ci_mem {y : Fin 2 → ℝ} (h : y 0 * y 0 + y 1 * y 1 = 1) : y ∈ Basic Eci ∅ := by
  refine ⟨fun p hp => ?_, fun p hp => absurd hp (Finset.notMem_empty p)⟩
  rw [Finset.mem_singleton.1 hp]; simp [ev]; linear_combination h

theorem mem_hc {y : Fin 2 → ℝ} (h : y ∈ Basic Eci Hci) : 0 < y 0 := by
  have := h.2 _ (Finset.mem_singleton_self _)
  simpa [ev] using this

def tr (u w : ℝ) : Fin 4 → EV 5 := ![![1, 0, 0, 0, 0], ![1, 0, 1, 0, 0], ![1, 0, 0, u, w], ![1, 0, 0, -w, u]]

theorem tr_li {u w : ℝ} (h : u * u + w * w = 1) : LinearIndependent ℝ (tr u w) := by
  rw [Fintype.linearIndependent_iff]
  intro c q
  have e : ∀ a, ∑ i, c i * tr u w i a = 0 := fun a => by simpa [Finset.sum_apply] using congrFun q a
  have e1 := e 0; have e2 := e 2; have e3 := e 3; have e4 := e 4
  simp [Fin.sum_univ_four, tr] at e1 e2 e3 e4
  have c2 : c 2 = 0 := by linear_combination u * e3 + w * e4 - c 2 * h
  have c3 : c 3 = 0 := by linear_combination u * e4 - w * e3 - c 3 * h
  intro i; fin_cases i
  · show c 0 = 0; rw [e2, c2, c3] at e1; linarith
  exacts [e2, c2, c3]

theorem tr_pos (u w : ℝ) : Pos2 tg (tr u w) ![0, 1, 0, 0, 0] ![1, 0, 0, 0, 0] :=
  ⟨fun v => by fin_cases v <;> simp [tg, dotProduct, Fin.sum_univ_five], fun v => by fin_cases v <;> simp [tg, dotProduct, Fin.sum_univ_five], fun v => by fin_cases v <;> simp [tr, dotProduct, Fin.sum_univ_five], fun v => by fin_cases v <;> simp [tr, dotProduct, Fin.sum_univ_five]⟩

theorem tr_reg {H : Finset (MvPolynomial (Fin 2) ℚ)} (v : Fin 4) (a : Fin 5) : Reg Eci H fun y => tr (y.1 0) (y.1 1) v a := by
  have x0 : Reg Eci H fun _ => (0 : ℝ) := PT4.Fa.Reg.zero
  have x1 : Reg Eci H fun _ => (1 : ℝ) := PT4.Fa.Reg.one
  have u : Reg Eci H fun y => y.1 0 := ⟨MvPolynomial.X 0, 1, fun y => by simp [ev]⟩
  have w : Reg Eci H fun y => y.1 1 := ⟨MvPolynomial.X 1, 1, fun y => by simp [ev]⟩
  have nw : Reg Eci H fun y => -y.1 1 := ⟨-MvPolynomial.X 1, 1, fun y => by simp [ev]⟩
  fin_cases v <;> fin_cases a
  exacts [x1, x0, x0, x0, x0, x1, x0, x1, x0, x0, x1, x0, x0, u, w, x1, x0, x0, nw, u]

/-- each member is a system of two disjoint facets of a 4-polytope; the family is regular, the face lists are constant -/
theorem turn_sys (y : Basic Eci ∅) : Fac3 (Set.univ : Set (Set (Fin 4))) tg ∧ Fac3 (Set.univ : Set (Set (Fin 4))) (tr (y.1 0) (y.1 1)) ∧ IsSys tg (tr (y.1 0) (y.1 1)) := by
  have a := fac3_li tg_li; have b := fac3_li (tr_li (mem_ci y.2))
  exact ⟨a, b, (sysIff _ _ _ _ _ _ a b).2 ⟨_, _, tr_pos _ _⟩⟩

/-! ## No frame map over the circle is null-homotopic -/
/-- the differences of the vertices of a corner, in the common plane -/
def BB (G : Fin 4 → EV 5) (a b c d : Fin 4) : M3 := Matrix.of fun i j => G (![b, c, d] j) i.succ.succ - G a i.succ.succ

theorem frm_c {G : Fin 4 → EV 5} {l : EV 5} {κ : ℝ} (hk : ∀ v, l ⬝ᵥ G v = κ) (a b c d : Fin 4) (j : Fin 3) (x : Fin 5) : Jl.frm l G a b c d j x = κ⁻¹ * (G (![b, c, d] j) x - G a x) := by
  fin_cases j <;> simp [Jl.frm, nr, hk, mul_sub]

theorem bb_ne {G : Fin 4 → EV 5} {l : EV 5} {κ : ℝ} (hk : ∀ v, l ⬝ᵥ G v = κ) (g0 : ∀ v v', G v 0 = G v' 0) (g1 : ∀ v v', G v 1 = G v' 1) {a b c d : Fin 4} (li : ∀ v : Fin 3 → ℝ, ∑ j, v j • Jl.frm l G a b c d j = 0 → v = 0) : (BB G a b c d).det ≠ 0 := fun q => by
  obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 q
  refine v0 (li v (funext fun x => ?_))
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, frm_c hk, Pi.zero_apply]
  refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun i => ?_) x) x
  · exact Finset.sum_eq_zero fun j _ => by rw [g0 _ a]; ring
  · exact Finset.sum_eq_zero fun j _ => by
      show v j * (κ⁻¹ * (G _ 1 - G a 1)) = 0
      rw [g1 _ a]; ring
  · have := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, BB, Matrix.of_apply, Pi.zero_apply] at this
    calc _ = κ⁻¹ * ∑ j, (G (![b, c, d] j) i.succ.succ - G a i.succ.succ) * v j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [this, mul_zero]

theorem bb_tr (u w : ℝ) (a b c d : Fin 4) : BB (tr u w) a b c d = PT4.Jo.Rx u w * BB tg a b c d := by
  have e : ∀ v (i : Fin 3), tr u w v i.succ.succ = ∑ k : Fin 3, PT4.Jo.Rx u w i k * tg v k.succ.succ := fun v i => by
    fin_cases v <;> fin_cases i <;> simp [tr, tg, PT4.Jo.Rx, Fin.sum_univ_three]
  ext i j
  simp only [BB, Matrix.mul_apply, Matrix.of_apply, e, mul_sub, Finset.sum_sub_distrib]

/-- the Gram-Schmidt part of a positive multiple of the rotation is the rotation -/
theorem rg_rot {c u w : ℝ} (c0 : 0 < c) (h : u * u + w * w = 1) : Rg (c • PT4.Jo.Rx u w) = PT4.Jo.Rx u w := by
  have h1 : Real.sqrt (c * c) = c := Real.sqrt_mul_self c0.le
  have h2 : Real.sqrt (c * c * (c * c)) = c * c := Real.sqrt_mul_self (mul_pos c0 c0).le
  have n1 : PT4.Jo.nm (q0 (c • PT4.Jo.Rx u w)) = ![1, 0, 0] := by
    have : PT4.Jo.nq (q0 (c • PT4.Jo.Rx u w)) = c * c := by simp [PT4.Jo.nq, q0, PT4.Jo.Rx]
    funext i; unfold PT4.Jo.nm; rw [this, h1]
    fin_cases i <;> simp [q0, PT4.Jo.Rx, c0.ne']
  have n2 : PT4.Jo.nm (PT4.Jo.cr (q0 (c • PT4.Jo.Rx u w)) (q1 (c • PT4.Jo.Rx u w))) = ![0, -w, u] := by
    have : PT4.Jo.nq (PT4.Jo.cr (q0 (c • PT4.Jo.Rx u w)) (q1 (c • PT4.Jo.Rx u w))) = c * c * (c * c) := by
      simp [PT4.Jo.nq, PT4.Jo.cr, q0, q1, PT4.Jo.Rx]; linear_combination c ^ 4 * h
    funext i; unfold PT4.Jo.nm; rw [this, h2]
    fin_cases i <;> simp [PT4.Jo.cr, q0, q1, PT4.Jo.Rx] <;> field_simp
  unfold Rg PT4.Jo.gs; rw [n1, n2]
  ext i j; fin_cases i <;> fin_cases j <;> simp [PT4.Jo.fr3, PT4.Jo.Rx]

theorem turn_not : ¬ NullFrN Set.univ Set.univ (fun _ : Basic Eci ∅ => tg) fun y => tr (y.1 0) (y.1 1) := by
  rintro ⟨l1, l2, a, b, c, d, A, B, a', b', c', d', A', B', M, -, -, ps, C, C', rel, K, Ho, k1, k2, k3, k4⟩
  have T := fun y => turn_sys y
  have m1 : ∀ y v, l1 y ⬝ᵥ tg v = l1 y 1 := fun y v => by
    have h := fun v => (ps y).b1 v
    have o := mem_ci y.2
    have e0 := h 0; have e1 := h 1; have e2 := h 2; have e3 := h 3
    simp [tr, dotProduct, Fin.sum_univ_five] at e0 e1 e2 e3
    rw [e0] at e1 e2 e3
    have f3 : l1 y 3 = 0 := by linear_combination y.1 0 * e2 - y.1 1 * e3 - l1 y 3 * o
    have f4 : l1 y 4 = 0 := by linear_combination y.1 1 * e2 + y.1 0 * e3 - l1 y 4 * o
    have f2 : l1 y 2 = 0 := by linarith
    fin_cases v <;> simp [tg, dotProduct, Fin.sum_univ_five, f2, f3, f4]
  have m2 : ∀ y v, l2 y ⬝ᵥ tr (y.1 0) (y.1 1) v = l2 y 0 := fun y v => by
    have h := fun v => (ps y).a2 v
    have e0 := h 0; have e1 := h 1; have e2 := h 2; have e3 := h 3
    simp [tg, dotProduct, Fin.sum_univ_five] at e0 e1 e2 e3
    rw [e0] at e1 e2 e3
    have f2 : l2 y 2 = 0 := by linarith
    have f3 : l2 y 3 = 0 := by linarith
    have f4 : l2 y 4 = 0 := by linarith
    fin_cases v <;> simp [tr, dotProduct, Fin.sum_univ_five, f2, f3, f4]
  have p1 : ∀ y, 0 < l1 y 1 := fun y => by rw [← m1 y 0]; exact (ps y).a1 0
  have p2 : ∀ y, 0 < l2 y 0 := fun y => by rw [← m2 y 0]; exact (ps y).b2 0
  let y0 : Basic Eci ∅ := ⟨![1, 0], ci_mem (by simp)⟩
  have b1 : (BB tg a b c d).det ≠ 0 := bb_ne (m1 y0) (fun v v' => by fin_cases v <;> fin_cases v' <;> rfl) (fun v v' => by fin_cases v <;> fin_cases v' <;> rfl) fun v hv => frm_li (T y0).1 (ps y0) C a' hv
  have b2 : (BB tg a' b' c' d').det ≠ 0 := by
    have := bb_ne (m2 y0) (fun v v' => by fin_cases v <;> fin_cases v' <;> rfl) (fun v v' => by fin_cases v <;> fin_cases v' <;> rfl) fun v hv => frm_li (T y0).2.1 (ps y0).symm C' a hv
    rw [bb_tr, Matrix.det_mul] at this; exact right_ne_zero_of_mul this
  have key : ∀ y, BB tg a b c d * M y = (l1 y 1 * (l2 y 0)⁻¹) • (PT4.Jo.Rx (y.1 0) (y.1 1) * BB tg a' b' c' d') := fun y => by
    rw [← bb_tr]; ext i j
    have := congrFun (rel y j) i.succ.succ
    rw [Finset.sum_apply, frm_c (m2 y)] at this
    simp only [Pi.smul_apply, smul_eq_mul, frm_c (m1 y)] at this
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    show ∑ k, (tg _ _ - tg _ _) * M y k j = _ * (tr _ _ _ _ - tr _ _ _ _)
    rw [mul_assoc, this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by have := (p1 y).ne'; field_simp
  let Z : I × Basic Eci ∅ → M3 := fun x => BB tg a b c d * Ho x * (BB tg a' b' c' d')⁻¹
  have Zd : ∀ x, (Z x).det ≠ 0 := fun x => by
    simp only [Z]; rw [Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero b1 (k2 x)) (by rw [det_nonsing_inv]; exact (Ring.inverse_eq_inv (BB tg a' b' c' d').det).symm ▸ inv_ne_zero b2)
  have Zc : ∀ i j, (fun x => Z x i j) ∈ {f : I × Basic Eci ∅ → ℝ | Continuous f} := fun i j => by
    have c : Continuous Ho := continuous_matrix k1
    have : Continuous Z := (continuous_const.matrix_mul c).matrix_mul continuous_const
    exact (continuous_apply j).comp ((continuous_apply i).comp this)
  have Z1 : ∀ y, Z (1, y) = (l1 y 1 * (l2 y 0)⁻¹) • PT4.Jo.Rx (y.1 0) (y.1 1) := fun y => by
    simp only [Z, k4]; rw [key, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 b2), Matrix.mul_one]
  have Z0 : ∀ y y', Z (0, y) = Z (0, y') := fun y y' => by simp only [Z, k3]
  let j : C(PT4.Jo.Ci, Basic Eci ∅) := ⟨fun x => ⟨![x.1.1, x.1.2], ci_mem x.2⟩, Continuous.subtype_mk (continuous_pi fun i => by fin_cases i; exacts [continuous_fst.comp continuous_subtype_val, continuous_snd.comp continuous_subtype_val]) _⟩
  have e := c_rg (PT4.Jl.cont_cls _) Zc Zd
  refine PT4.Jo.circle_not ⟨⟨Rg (Z (0, y0)), PT4.Jo.gs_mem (cr_q (Zd _))⟩, ContinuousMap.Homotopic.symm ⟨⟨⟨fun x => ⟨Rg (Z (x.1, j x.2)), PT4.Jo.gs_mem (cr_q (Zd _))⟩, ent_cont fun i k => (e i k).comp (continuous_fst.prodMk (j.continuous.comp continuous_snd))⟩, fun x => Subtype.ext (congrArg Rg (Z0 _ _)), fun x => Subtype.ext ?_⟩⟩⟩
  show Rg (Z (1, j x)) = PT4.Jo.Rx x.1.1 x.1.2
  rw [Z1]
  exact rg_rot (mul_pos (p1 _) (inv_pos.2 (p2 _))) x.2

/-- NOT REALIZED over the circle (from the core of the half "only if") -/
theorem turn_not_realized (HN : FacetNull) : ¬ RealizedF Eci ∅ Set.univ Set.univ (fun _ => tg) fun y => tr (y.1 0) (y.1 1) := fun R =>
  turn_not (nullFrG_N (facetOnly_of HN ⟨![1, 0], ci_mem (by simp)⟩ (fun v a => by fin_cases v <;> fin_cases a <;> first | exact PT4.Fa.Reg.zero | exact PT4.Fa.Reg.one) tr_reg (fun y => (turn_sys y).1) (fun y => (turn_sys y).2.1) R))

/-! ## The half circle -/
theorem half_null : NullFrG Set.univ Set.univ (fun _ : Basic Eci Hci => tg) fun y => tr (y.1 0) (y.1 1) := by
  unfold NullFrG; rw [csF_eq (basic_dn _ _), csG_eq (basic_dn _ _)]
  have hF := cd_cls (Basic Eci Hci)
  have hG := cdt_cls (Basic Eci Hci)
  have o := cls_one hG; have z := cls_zero hG
  have crd : ∀ i, (fun x : I × Basic Eci Hci => x.2.1 i) ∈ CDT (Basic Eci Hci) := fun i => cdt_snd ⟨(continuous_apply i).comp continuous_subtype_val, _, DF.crd i, fun _ => rfl⟩
  have t := cdt_tm (Basic Eci Hci)
  let p : I × Basic Eci Hci → ℝ := fun x => (1 - x.1.1) + x.1.1 * x.2.1 0
  let q : I × Basic Eci Hci → ℝ := fun x => x.1.1 * x.2.1 1
  have hp : p ∈ CDT (Basic Eci Hci) := hG.add _ (cls_sub hG o t) _ (hG.mul _ t _ (crd 0))
  have hq : q ∈ CDT (Basic Eci Hci) := hG.mul _ t _ (crd 1)
  have hn : (fun x => -q x) ∈ CDT (Basic Eci Hci) := by have := cls_sub hG z hq; simpa using this
  have p0 : ∀ x, 0 < p x := fun x => by
    have u := mem_hc x.2.2
    rcases x.1.2.1.eq_or_lt with h | h
    · simp only [p]; rw [← h]; norm_num
    · have := mul_pos h u; have := x.1.2.2; simp only [p]; linarith
  refine ⟨fun _ => ![0, 1, 0, 0, 0], fun _ => ![1, 0, 0, 0, 0], 0, 1, 2, 3, cot 3, cot 2, 0, 1, 2, 3, cot 3, cot 2, fun y => PT4.Jo.Rx (y.1 0) (y.1 1), fun a => ?_, fun a => ?_, fun y => tr_pos _ _, cor_cot, cor_cot, fun y j => ?_, 1, fun x => PT4.Jo.Rx (p x) (q x), fun i j => ?_, fun x => ?_, fun y => ?_, fun y => ?_⟩
  · fin_cases a; exacts [cls_zero hF, cls_one hF, cls_zero hF, cls_zero hF, cls_zero hF]
  · fin_cases a; exacts [cls_one hF, cls_zero hF, cls_zero hF, cls_zero hF, cls_zero hF]
  · funext a
    fin_cases j <;> fin_cases a <;> simp [Jl.frm, nr, tg, tr, PT4.Jo.Rx, Fin.sum_univ_three, dotProduct, Fin.sum_univ_five]
  · fin_cases i <;> fin_cases j
    exacts [o, z, z, z, hp, hn, z, hq, hp]
  · have := mul_pos (p0 x) (p0 x)
    have e : (PT4.Jo.Rx (p x) (q x)).det = p x * p x + q x * q x := by simp [PT4.Jo.Rx, det_fin_three]
    rw [e]; nlinarith [mul_self_nonneg (q x)]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [PT4.Jo.Rx, p, q]
  · simp [p, q]

/-- REALIZED over the half circle, no hypothesis -/
theorem half_realized : RealizedF Eci Hci Set.univ Set.univ (fun _ => tg) fun y => tr (y.1 0) (y.1 1) :=
  facetIfS _ Eci Hci ⟨![1, 0], ⟨(ci_mem (by simp)).1, fun p hp => by rw [Finset.mem_singleton.1 hp]; simp [ev]⟩⟩ _ _ _ _ _ _ (fun v a => by fin_cases v <;> fin_cases a <;> first | exact PT4.Fa.Reg.zero | exact PT4.Fa.Reg.one) tr_reg
    (fun _ => fac3_li tg_li) (fun y => fac3_li (tr_li (mem_ci y.2))) half_null

end PT4.Jf
