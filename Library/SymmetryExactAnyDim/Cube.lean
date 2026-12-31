/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.FormNumbers
public import Library.FacetAllDim.LayDef

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Psi is a linear automorphism of R^5 x R^r that is the factor k > 0 on R^5, and Psi (0, e_j) has no row coordinates. For each j there is a place M_j; at the four points (x, z) at distance 1 from (M_j, 0) and for each S with j in S the form F(x, z, S) is nonneg on the images of (0, e_j), (1, -e_j) and of the link cap (|P - (M_j, 0)|^2 - 4, 3 e_j); one form F(x0, z0, empty) is nonneg on the images of the first two. The same holds for the inverse of Psi and 1/k. Then Psi = k.

The r further directions of a host are fixed by the link cells.
`half`: the value of F at the image of the link cap is k (1 - 4) + 3 F(Psi (0, e_j)) >= 0, and F(Psi (1, -e_j)) = k - F(Psi (0, e_j)) >= 0; so F(Psi (0, e_j)) = k for each S with j in S and at three places x. So Psi (0, e_j) = (a_j, (k - a_j) e_j) with a constant a_j, and 0 <= a_j <= k from the form with S empty. The same for the inverse with a'_j >= 0. The composite gives a_j / k + (k - a_j) a'_j = 0, so a_j = 0.

Notes on the statements. No cited theorem.

=== STATEMENTS
* Fv_vS, half, cub : The r further directions of a host are fixed by the link cells. Psi is a linear automorphism of R^5 x R^r that is the factor k > 0 on R^5, and Psi (0, e_j) has no row coordinates. For each j there is a place M_j; at the four points (x, z) at distance 1 from (M_j, 0) and for each S with j in S the form F(x, z, S) is nonneg on the images of (0, e_j), (1, -e_j) and of the link cap (|P - (M_j, 0)|^2 - 4, 3 e_j); one form F(x0, z0, empty) is nonneg on the images of the first two. The same holds for the inverse of Psi and 1/k. Then Psi = k.
-/

/-! # Symmetry exact any dim: cube

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.Nls PT4.Ng

open PT4.Dim (F5 FF)

open PT4.Dim.Lay (lnk sq)

namespace PT4.Syd.Rw

variable {r : ℕ}

/-- the parameter of the cell row z and the corner S -/
noncomputable def vS (z : ℝ) (S : Finset (Fin r)) : VK r := (z, z ^ 2, fun j => if j ∈ S then 1 else 0)

theorem Fv_vS (x z : ℝ) (S : Finset (Fin r)) (e : FF r) : Fv x (vS z S) e = e.1 0 + e.1 1 * x + e.1 2 * x ^ 2 + e.1 3 * z + e.1 4 * z ^ 2 + ∑ j ∈ S, e.2 j := by
  have : ∑ j, (if j ∈ S then (1 : ℝ) else 0) * e.2 j = ∑ j ∈ S, e.2 j := by simp [ite_mul]
  show ba x e + (z * e.1 3 + z ^ 2 * e.1 4 + ∑ j, (if j ∈ S then (1 : ℝ) else 0) * e.2 j) = _
  rw [this]; unfold ba; ring

/-- the vector 1 - s_j -/
def oq (j : Fin r) : FF r := (PT4.Dim.one, -Pi.single j 1)

theorem half {Ψ : FF r →ₗ[ℝ] FF r} {κ : ℝ} (κ0 : 0 < κ) (hκ : ∀ e : F5, Ψ (e, 0) = κ • (e, 0)) (h34 : ∀ j, (Ψ (es j)).1 3 = 0 ∧ (Ψ (es j)).1 4 = 0) (M : Fin r → ℝ)
    (p1 : ∀ j i S, j ∈ S → 0 ≤ Fv (sq (M j) 0 1 i).1 (vS (sq (M j) 0 1 i).2 S) (Ψ (oq j)) ∧ 0 ≤ Fv (sq (M j) 0 1 i).1 (vS (sq (M j) 0 1 i).2 S) (Ψ (lnk (M j) j)))
    {x0 z0 : ℝ} (p0 : ∀ j, 0 ≤ Fv x0 (vS z0 ∅) (Ψ (es j)) ∧ 0 ≤ Fv x0 (vS z0 ∅) (Ψ (oq j))) (j : Fin r) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ κ ∧ Ψ (es j) = (a • PT4.Dim.one, (κ - a) • Pi.single j 1) := by
  classical
  have eq : Ψ (oq j) = κ • (PT4.Dim.one, 0) + (-1 : ℝ) • Ψ (es j) := by
    rw [← hκ, ← map_smul, ← map_add]; congr 1; ext <;> simp [oq, es]
  have el : Ψ (lnk (M j) j) = κ • ((![M j ^ 2 - 4, -2 * M j, 1, 0, 1] : F5), 0) + (3 : ℝ) • Ψ (es j) := by
    rw [← hκ, ← map_smul, ← map_add]; congr 1; ext <;> simp [lnk, es]
  have one1 : ∀ x (v : VK r), Fv x v (PT4.Dim.one, 0) = 1 := fun x v => by simp [Fv, ba, PT4.Dim.one]
  have val : ∀ i S, j ∈ S → Fv (sq (M j) 0 1 i).1 (vS (sq (M j) 0 1 i).2 S) (Ψ (es j)) = κ := fun i S hS => by
    obtain ⟨a, b⟩ := p1 j i S hS
    rw [eq, Fv_add, Fv_smul, Fv_smul, one1] at a
    rw [el, Fv_add, Fv_smul, Fv_smul] at b
    have c : Fv (sq (M j) 0 1 i).1 (vS (sq (M j) 0 1 i).2 S) ((![M j ^ 2 - 4, -2 * M j, 1, 0, 1] : F5), 0) = -3 := by
      rw [Fv_vS]; fin_cases i <;> simp [PT4.Dim.Lay.sq] <;> ring
    rw [c] at b
    linarith
  obtain ⟨h3, h4⟩ := h34 j
  have offs : ∀ i, i ≠ j → (Ψ (es j)).2 i = 0 := fun i ij => by
    have a := val 0 {j} (Finset.mem_singleton_self j)
    have b := val 0 {i, j} (by simp)
    rw [Fv_vS] at a b
    rw [Finset.sum_singleton] at a
    rw [Finset.sum_pair ij] at b
    linarith
  have v0 := val 0 {j} (Finset.mem_singleton_self j)
  have v1 := val 1 {j} (Finset.mem_singleton_self j)
  have v2 := val 2 {j} (Finset.mem_singleton_self j)
  rw [Fv_vS, Finset.sum_singleton, h3, h4] at v0 v1 v2
  simp only [PT4.Dim.Lay.sq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero] at v0 v1 v2
  have a2 : (Ψ (es j)).1 2 = 0 := by linarith
  have a1 : (Ψ (es j)).1 1 = 0 := by rw [a2] at v0 v2; linarith
  have a0 : (Ψ (es j)).2 j = κ - (Ψ (es j)).1 0 := by rw [a1, a2] at v2; linarith
  obtain ⟨u0, u1⟩ := p0 j
  rw [eq, Fv_add, Fv_smul, Fv_smul, one1] at u1
  have u2 : Fv x0 (vS z0 ∅) (Ψ (es j)) = (Ψ (es j)).1 0 := by rw [Fv_vS, a1, a2, h3, h4]; simp
  rw [u2] at u0 u1
  refine ⟨(Ψ (es j)).1 0, u0, by linarith, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · fin_cases i
    · simp [PT4.Dim.one]
    · simpa [PT4.Dim.one] using a1
    · simpa [PT4.Dim.one] using a2
    · simpa [PT4.Dim.one] using h3
    · simpa [PT4.Dim.one] using h4
  · by_cases ij : i = j
    · subst ij; simpa using a0
    · simpa [Pi.single_eq_of_ne ij] using offs i ij

/-- PSI IS ONE FACTOR -/
theorem cub (Ψ : FF r ≃ₗ[ℝ] FF r) {κ : ℝ} (κ0 : 0 < κ) (hκ : ∀ e : F5, Ψ (e, 0) = κ • (e, 0)) (h34 : ∀ j, (Ψ (es j)).1 3 = 0 ∧ (Ψ (es j)).1 4 = 0) (h34' : ∀ j, (Ψ.symm (es j)).1 3 = 0 ∧ (Ψ.symm (es j)).1 4 = 0) (M : Fin r → ℝ) {x0 z0 : ℝ}
    (p1 : ∀ j i S, j ∈ S → 0 ≤ Fv (sq (M j) 0 1 i).1 (vS (sq (M j) 0 1 i).2 S) (Ψ (oq j)) ∧ 0 ≤ Fv (sq (M j) 0 1 i).1 (vS (sq (M j) 0 1 i).2 S) (Ψ (lnk (M j) j)))
    (p0 : ∀ j, 0 ≤ Fv x0 (vS z0 ∅) (Ψ (es j)) ∧ 0 ≤ Fv x0 (vS z0 ∅) (Ψ (oq j)))
    (p1' : ∀ j i S, j ∈ S → 0 ≤ Fv (sq (M j) 0 1 i).1 (vS (sq (M j) 0 1 i).2 S) (Ψ.symm (oq j)) ∧ 0 ≤ Fv (sq (M j) 0 1 i).1 (vS (sq (M j) 0 1 i).2 S) (Ψ.symm (lnk (M j) j)))
    (p0' : ∀ j, 0 ≤ Fv x0 (vS z0 ∅) (Ψ.symm (es j)) ∧ 0 ≤ Fv x0 (vS z0 ∅) (Ψ.symm (oq j))) (e : FF r) : Ψ e = κ • e := by
  have hκ' : ∀ e : F5, Ψ.symm (e, 0) = κ⁻¹ • (e, 0) := fun e => by
    apply Ψ.injective
    rw [Ψ.apply_symm_apply, map_smul, hκ, smul_smul, inv_mul_cancel₀ κ0.ne', one_smul]
  have key : ∀ j, Ψ (es j) = κ • es j := fun j => by
    obtain ⟨a, a0, a1, ha⟩ := half (Ψ := Ψ.toLinearMap) κ0 hκ h34 M p1 p0 j
    obtain ⟨b, b0, b1, hb⟩ := half (Ψ := Ψ.symm.toLinearMap) (inv_pos.2 κ0) hκ' h34' M p1' p0' j
    have ha : Ψ (es j) = _ := ha
    have hb : Ψ.symm (es j) = _ := hb
    have c : es j = a • κ⁻¹ • ((PT4.Dim.one, 0) : FF r) + (κ - a) • Ψ.symm (es j) := by
      rw [← hκ', ← map_smul, ← map_smul, ← map_add]
      apply Ψ.injective
      rw [Ψ.apply_symm_apply, ha]; ext <;> simp [es]
    have d := congrFun (congrArg Prod.fst c) 0
    rw [hb] at d
    simp [es, PT4.Dim.one] at d
    have d1 : 0 ≤ a * κ⁻¹ := mul_nonneg a0 (inv_pos.2 κ0).le
    have d2 : 0 ≤ (κ - a) * b := mul_nonneg (by linarith) b0
    have az : a = 0 := (mul_eq_zero.1 (show a * κ⁻¹ = 0 by linarith)).resolve_right (inv_ne_zero κ0.ne')
    rw [ha, az]; ext <;> simp [es]
  have sp : e = (e.1, 0) + ∑ j, e.2 j • es j := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · rw [Prod.fst_add, Prod.fst_sum, Finset.sum_eq_zero fun j _ => by simp [es], add_zero]
    · rw [Prod.snd_add, Prod.snd_sum]; simp [es, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [sp]
  conv_rhs => rw [sp]
  rw [map_add, map_sum, hκ, smul_add, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, key, smul_comm]

end PT4.Syd.Rw
