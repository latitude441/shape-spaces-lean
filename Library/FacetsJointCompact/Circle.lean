/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.AllChoices
public import Library.FacetsJointOnlyIf.Triple
public import Library.TwoFacetsJoint.FullTurn

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
S = the unit circle; the third tetrahedron is at the point u = (y_0, y_1, 0) of the sphere.

Control for the exact theorem: one family, the condition holds over a circle and fails over the 2-sphere.
The circle is contracted in the sphere through the upper half: h(t, y) = (t y_0, t y_1, sqrt(1 - t^2)), h(0, y) = (0, 0, 1); then `null_pull`. `g3_class`: the 8 vectors of the first two tetrahedra F_1, F_0 satisfy F_0v - F_0w = F_1v - F_1w. If T multiplies them by positive factors, all these factors are equal; the vectors span R^5, so T is a multiple of 1, and the first coordinates give u = u'.

Notes on the statements. The definitions are imported and not changed. No hypothesis, no cited theorem. That the circle is not contractible is not stated.

=== STATEMENTS
* circ, sphere_no, g3_class : Control for the exact theorem: one family, the condition holds over a circle and fails over the 2-sphere. S = the unit circle; the third tetrahedron is at the point u = (y_0, y_1, 0) of the sphere.
-/

/-! # Facets joint compact: circle

An extract: this file holds only a part of the declarations of a larger file. -/

open Matrix unitInterval Module MvPolynomial

set_option linter.unusedSectionVars false

namespace PT4.JqE

open PT4.Jc

open PT4.Jl hiding frm_li

open PT4.Dm PT4.Fp PT4.Jf PT4.Mf PT4.Jk PT4.Js

open PT4.Ari (Basic)

theorem s0 (z0 z1 z2 z3 z4 : ℝ) : z0 = (z0 / 4 + 5 / 2 * (z1 * 1 + z2 * 1 + z3 * 1)) * (1) + (z0 / 4 + 5 / 2 * (z1 * 1 + z2 * -1 + z3 * -1)) * (1) + (z0 / 4 + 5 / 2 * (z1 * -1 + z2 * 1 + z3 * -1)) * (1) + (z0 / 4 + 5 / 2 * (z1 * -1 + z2 * -1 + z3 * 1)) * (1) + (z4 / 4) * ((1) - (1)) := by ring

theorem s1 (z0 z1 z2 z3 z4 : ℝ) : z1 = (z0 / 4 + 5 / 2 * (z1 * 1 + z2 * 1 + z3 * 1)) * (1 / 10) + (z0 / 4 + 5 / 2 * (z1 * 1 + z2 * -1 + z3 * -1)) * (1 / 10) + (z0 / 4 + 5 / 2 * (z1 * -1 + z2 * 1 + z3 * -1)) * (-1 / 10) + (z0 / 4 + 5 / 2 * (z1 * -1 + z2 * -1 + z3 * 1)) * (-1 / 10) + (z4 / 4) * ((1 / 10) - (1 / 10)) := by ring

theorem s2 (z0 z1 z2 z3 z4 : ℝ) : z2 = (z0 / 4 + 5 / 2 * (z1 * 1 + z2 * 1 + z3 * 1)) * (1 / 10) + (z0 / 4 + 5 / 2 * (z1 * 1 + z2 * -1 + z3 * -1)) * (-1 / 10) + (z0 / 4 + 5 / 2 * (z1 * -1 + z2 * 1 + z3 * -1)) * (1 / 10) + (z0 / 4 + 5 / 2 * (z1 * -1 + z2 * -1 + z3 * 1)) * (-1 / 10) + (z4 / 4) * ((1 / 10) - (1 / 10)) := by ring

theorem s3 (z0 z1 z2 z3 z4 : ℝ) : z3 = (z0 / 4 + 5 / 2 * (z1 * 1 + z2 * 1 + z3 * 1)) * (1 / 10) + (z0 / 4 + 5 / 2 * (z1 * 1 + z2 * -1 + z3 * -1)) * (-1 / 10) + (z0 / 4 + 5 / 2 * (z1 * -1 + z2 * 1 + z3 * -1)) * (-1 / 10) + (z0 / 4 + 5 / 2 * (z1 * -1 + z2 * -1 + z3 * 1)) * (1 / 10) + (z4 / 4) * ((1 / 10) - (1 / 10)) := by ring

theorem s4 (z0 z1 z2 z3 z4 : ℝ) : z4 = (z0 / 4 + 5 / 2 * (z1 * 1 + z2 * 1 + z3 * 1)) * (0) + (z0 / 4 + 5 / 2 * (z1 * 1 + z2 * -1 + z3 * -1)) * (0) + (z0 / 4 + 5 / 2 * (z1 * -1 + z2 * 1 + z3 * -1)) * (0) + (z0 / 4 + 5 / 2 * (z1 * -1 + z2 * -1 + z3 * 1)) * (0) + (z4 / 4) * ((4) - (0)) := by ring

theorem g30 (u : Fin 3 → ℝ) (v : Fin 4) : g3 u 0 v = ![1, q4 v 0 / 10, q4 v 1 / 10, q4 v 2 / 10, 4] := rfl

theorem g31 (u : Fin 3 → ℝ) (v : Fin 4) : g3 u 1 v = ![1, q4 v 0 / 10, q4 v 1 / 10, q4 v 2 / 10, 0] := rfl

theorem q4v : (q4 0 = ![1, 1, 1] ∧ q4 1 = ![1, -1, -1]) ∧ q4 2 = ![-1, 1, -1] ∧ q4 3 = ![-1, -1, 1] := ⟨⟨rfl, rfl⟩, rfl, rfl⟩

theorem sq0 (z : EV 5) (u : Fin 3 → ℝ) : z = ∑ v, (z 0 / 4 + 5 / 2 * (z 1 * q4 v 0 + z 2 * q4 v 1 + z 3 * q4 v 2)) • g3 u 1 v + (z 4 / 4) • (g3 u 0 0 - g3 u 1 0) := by
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := q4v
  have e : ∀ k, z k = (∑ v, (z 0 / 4 + 5 / 2 * (z 1 * q4 v 0 + z 2 * q4 v 1 + z 3 * q4 v 2)) • g3 u 1 v + (z 4 / 4) • (g3 u 0 0 - g3 u 1 0)) k := by
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Fin.sum_univ_four, g30, g31, h0, h1, h2, h3, Fin.forall_fin_succ, Fin.succ_zero_eq_one, IsEmpty.forall_iff, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact s0 (z 0) (z 1) (z 2) (z 3) (z 4)
    · exact s1 (z 0) (z 1) (z 2) (z 3) (z 4)
    · exact s2 (z 0) (z 1) (z 2) (z 3) (z 4)
    · exact s3 (z 0) (z 1) (z 2) (z 3) (z 4)
    · exact s4 (z 0) (z 1) (z 2) (z 3) (z 4)
  exact funext e

/-- the joint class determines u -/
theorem g3_class {u u' : Fin 3 → ℝ} {T : EV 5 ≃ₗ[ℝ] EV 5} {k : Fin 3 → Fin 4 → ℝ} (h : ∀ j v, 0 < k j v ∧ T (g3 u j v) = k j v • g3 u' j v) : u = u' := by
  have r : ∀ v w, g3 u 0 v - g3 u 0 w = g3 u 1 v - g3 u 1 w := fun v w => by funext i; fin_cases i <;> simp [g3]
  have r' : ∀ v w, k 0 v • g3 u' 0 v - k 0 w • g3 u' 0 w = k 1 v • g3 u' 1 v - k 1 w • g3 u' 1 w := fun v w => by
    rw [← (h 0 v).2, ← (h 0 w).2, ← (h 1 v).2, ← (h 1 w).2, ← map_sub, ← map_sub, r]
  have b : ∀ v, k 0 v = k 0 0 := fun v => by have := congrFun (r' v 0) 4; simp [g3] at this; linarith
  have a : ∀ v, k 1 v = k 1 0 := fun v => by have := congrFun (r' v 0) 0; simp [g3] at this; linarith [b v]
  have ab : k 0 0 = k 1 0 := by have := congrFun (r' 1 0) 2; simp [g3, q4, b 1, a 1] at this; linarith
  have t : ∀ z, T z = k 1 0 • z := fun z => by
    have e0 : T (g3 u 0 0) = k 1 0 • g3 u 0 0 := by rw [(h 0 0).2, ab, g30, g30]
    have e1 : ∀ v, T (g3 u 1 v) = k 1 0 • g3 u 1 v := fun v => by rw [(h 1 v).2, a v, g31, g31]
    conv_lhs => rw [sq0 z u]
    conv_rhs => rw [sq0 z u]
    simp only [map_add, map_sum, map_smul, map_sub, e0, e1, smul_add, smul_sub, Finset.smul_sum, smul_comm (k 1 0)]
  have f := (h 2 0).2
  rw [t] at f
  have f0 := congrFun f 0
  simp [g3] at f0
  have k0 := (h 1 0).1.ne'
  rw [← f0] at f
  have f' := smul_right_injective _ k0 f
  funext i
  fin_cases i
  · have := congrFun f' 1; simpa [g3] using this
  · have := congrFun f' 2; simpa [g3] using this
  · have := congrFun f' 3; simpa [g3] using this

/-- the point of the equator -/
def eqt (y : Fin 2 → ℝ) : Fin 3 → ℝ := ![y 0, y 1, 0]

theorem eqt_1 {y : Fin 2 → ℝ} (h : y 0 * y 0 + y 1 * y 1 = 1) : eqt y 0 * eqt y 0 + eqt y 1 * eqt y 1 + eqt y 2 * eqt y 2 = 1 := by simp [eqt]; linarith

theorem ci_compact : IsCompact (Basic Eci ∅) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset fun y hy => ?_)
  · have : Basic Eci ∅ = {y : Fin 2 → ℝ | y 0 * y 0 + y 1 * y 1 = 1} := Set.ext fun y => ⟨mem_ci, ci_mem⟩
    rw [this]; exact isClosed_eq (by fun_prop) continuous_const
  · have := mem_ci hy
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; rw [Real.norm_eq_abs, abs_le]
    fin_cases i <;> constructor <;> simp <;> nlinarith [mul_self_nonneg (y 0), mul_self_nonneg (y 1)]

/-- the contraction of the equator in the sphere -/
noncomputable def cap (z : I × Basic Eci ∅) : Basic Esp ∅ := ⟨![z.1.1 * z.2.1 0, z.1.1 * z.2.1 1, Real.sqrt (1 - z.1.1 * z.1.1)], mem_sp.2 (by
  have h := mem_ci z.2.2
  have h1 : 0 ≤ 1 - z.1.1 * z.1.1 := by have := z.1.2.1; have := z.1.2.2; nlinarith
  have := Real.mul_self_sqrt h1
  simp only [cons_val_zero, cons_val_one, cons_val]
  linear_combination this + z.1.1 * z.1.1 * h)⟩

theorem cap_c : Continuous cap := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have a : Continuous fun z : I × Basic Eci ∅ => z.1.1 := continuous_subtype_val.comp continuous_fst
  have b : ∀ i, Continuous fun z : I × Basic Eci ∅ => z.2.1 i := fun i => (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  fin_cases i
  exacts [a.mul (b 0), a.mul (b 1), Real.continuous_sqrt.comp (continuous_const.sub (a.mul a))]

theorem eqt_null (j0 : Fin 3) : NullFrMN j0 (fun _ => (Set.univ : Set (Set (Fin 4)))) fun y : Basic Eci ∅ => g3 (eqt y.1) := by
  have := null_pull (S := Basic Eci ∅) (X := Basic Esp ∅) (by simp) (L := fun _ : Fin 3 => (Set.univ : Set (Set (Fin 4)))) (f := fun x => g3 x.1) (fun x j => g3_fac x.1 j) (fun j v a => reg_cont (ex_reg j v a)) (m := fun j x => l3 x.1 j) (fun j i => by
      have c : ∀ i, Continuous fun x : Basic Esp ∅ => x.1 i := fun i => (continuous_apply i).comp continuous_subtype_val
      have c' : ∀ i, Continuous fun x : Basic Esp ∅ => -2 * x.1 i := fun i => continuous_const.mul (c i)
      fin_cases j
      · exact continuous_const
      · exact continuous_const
      · fin_cases i
        exacts [continuous_const, c' 0, c' 1, c' 2, continuous_const]) (fun x => l3_pos (mem_sp.1 x.2)) j0 cap_c (x0 := ⟨![0, 0, 1], mem_sp.2 (by simp)⟩) fun y => Subtype.ext (by simp [cap])
  have e : (fun y : Basic Eci ∅ => g3 (cap (1, y)).1) = fun y : Basic Eci ∅ => g3 (eqt y.1) := funext fun y => congrArg g3 (by simp [cap, eqt])
  exact e ▸ this

/-- the same table with rational entries -/
def q4q : Fin 4 → Fin 3 → ℚ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

theorem q4q_c (v : Fin 4) (i : Fin 3) : q4 v i = (q4q v i : ℝ) := by fin_cases v <;> fin_cases i <;> simp [q4, q4q]

theorem eqt_reg (j : Fin 3) (v : Fin 4) (a : Fin 5) : Reg Eci ∅ fun y => g3 (eqt y.1) j v a := by
  have l : ∀ (p q r : ℚ) {f : Basic Eci ∅ → ℝ}, (∀ y, f y = p + q * y.1 0 + r * y.1 1) → Reg Eci ∅ f := fun p q r f h => ⟨C p + C q * X 0 + C r * X 1, 1, fun y => ⟨by simp [PT4.Ari.ev], by simp [PT4.Ari.ev, h]⟩⟩
  fin_cases j
  · fin_cases a
    · exact l 1 0 0 fun y => by simp [g3]
    · exact l (q4q v 0 / 10) 0 0 fun y => by simp [g3, q4q_c]; try ring
    · exact l (q4q v 1 / 10) 0 0 fun y => by simp [g3, q4q_c]; try ring
    · exact l (q4q v 2 / 10) 0 0 fun y => by simp [g3, q4q_c]; try ring
    · exact l 4 0 0 fun y => by simp [g3]
  · fin_cases a
    · exact l 1 0 0 fun y => by simp [g3]
    · exact l (q4q v 0 / 10) 0 0 fun y => by simp [g3, q4q_c]; try ring
    · exact l (q4q v 1 / 10) 0 0 fun y => by simp [g3, q4q_c]; try ring
    · exact l (q4q v 2 / 10) 0 0 fun y => by simp [g3, q4q_c]; try ring
    · exact l 0 0 0 fun y => by simp [g3]
  · fin_cases a
    · exact l 1 0 0 fun y => by simp [g3]
    · exact l (q4q v 0 / 10) 1 0 fun y => by simp [g3, eqt, q4q_c]; try ring
    · exact l (q4q v 1 / 10) 0 1 fun y => by simp [g3, eqt, q4q_c]; try ring
    · exact l (q4q v 2 / 10) 0 0 fun y => by simp [g3, eqt, q4q_c]; try ring
    · exact l 1 (q4q v 0 / 5) (q4q v 1 / 5) fun y => by simp [g3, eqt, q4q_c, uq]; try ring

/-- **CONTROL, THE CIRCLE** -/
theorem circ : (Basic Eci ∅).Nonempty ∧ IsCompact (Basic Eci ∅) ∧ (∀ j v a, Reg Eci ∅ fun y => g3 (eqt y.1) j v a) ∧ (∀ (y : Basic Eci ∅) j, Fac3 (Set.univ : Set (Set (Fin 4))) (g3 (eqt y.1) j)) ∧ (∀ y : Basic Eci ∅, IsSysM (g3 (eqt y.1))) ∧
    (∀ (y y' : Basic Eci ∅) (T : EV 5 ≃ₗ[ℝ] EV 5) (k : Fin 3 → Fin 4 → ℝ), (∀ j v, 0 < k j v ∧ T (g3 (eqt y.1) j v) = k j v • g3 (eqt y'.1) j v) → y = y') ∧
    ∀ j0 : Fin 3, NullFrMN j0 (fun _ => (Set.univ : Set (Set (Fin 4)))) fun y : Basic Eci ∅ => g3 (eqt y.1) :=
  ⟨⟨![1, 0], ci_mem (by simp)⟩, ci_compact, eqt_reg, fun y j => g3_fac _ j, fun y => sysM_of (g3_fac _) (l3_pos (eqt_1 (mem_ci y.2))) (i0 := 0) (i1 := 1) (by decide), fun y y' T k h => by
    have := g3_class h
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    exacts [congrFun this 0, congrFun this 1], eqt_null⟩

/-- **CONTROL, THE SPHERE** -/
theorem sphere_no : ¬ NullFrMN (S := Basic Esp ∅) (0 : Fin 3) (fun _ => (Set.univ : Set (Set (Fin 4)))) (fun y => g3 y.1) ∧ ¬ RealizedM Esp ∅ (fun _ => (Set.univ : Set (Set (Fin 4)))) fun y => g3 y.1 := ⟨not_null, not_real onlyIfM⟩

end PT4.JqE
