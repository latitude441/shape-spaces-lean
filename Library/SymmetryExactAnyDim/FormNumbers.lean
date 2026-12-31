/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.CountMap
public import Library.SymmetryExactAnyDim.Rows
public import Library.FacetEveryDimension.BaseDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Names v = columns, rows, caps of the core of the base, and further names w. y, y' : names -> R^5 x R^r; on the base names they are positive multiples of the vectors of the core (X, C) and (X', C'); the vectors (0, e_j) and (1, -e_j) are among the values. At the last column N1 + 100 each row q and each subset S of the r directions is a valid cell, and so are the rows 0 and M1 + 100 at the columns N1, N1 + 1 with S empty. Psi is a linear automorphism with Psi (y u) = l u y'(sigma u), l > 0, that takes columns to columns. Then X = X' and there is k > 0 with Psi (e, 0) = k (e, 0) for each e in R^5; the vectors Psi (0, e_j) have no row coordinates.

A linear map that permutes the vertex rays of two hosts in R^(r+5) is one factor on the base space R^5.
(A) `same_linB`: Psi = k on the plane of the columns, X = X'. (B) The forms F(p; z1, z2, om) that are the evaluation at p on the columns are nonneg on the host for (z1, z2, om) in K = polygon x cube, at the last column p; and a form of this kind that is nonneg on the rows, on (0, e_j) and on (1, -e_j) has its parameter in K. So F -> F o Psi / k is an affine automorphism of K, and `body` gives: the parts of Psi (row vectors) in R^r are 0 and the row part is k or the mirror; the mirror is excluded by the filler caps (`no_mirrorC`). (C) The rest: Psi (u3) = k u3 + a, Psi (u4) = k u4 + b with a, b in the column plane; the cells at the columns N1, N1 + 1, N1 + 100 and the rows 0, M1 + 100 give a = b = 0 at three places, so a = b = 0.

Notes on the statements. No cited theorem.

=== STATEMENTS
* poly_nonneg, Fv_nonneg, inb_rows : A linear map that permutes the vertex rays of two hosts in R^(r+5) is one factor on the base space R^5. Names v = columns, rows, caps of the core of the base, and further names w. y, y' : names -> R^5 x R^r; on the base names they are positive multiples of the vectors of the core (X, C) and (X', C'); the vectors (0, e_j) and (1, -e_j) are among the values. At the last column N1 + 100 each row q and each subset S of the r directions is a valid cell, and so are the rows 0 and M1 + 100 at the columns N1, N1 + 1 with S empty. Psi is a linear automorphism with Psi (y u) = l u y'(sigma u), l > 0, that takes columns to columns. Then X = X' and there is k > 0 with Psi (e, 0) = k (e, 0) for each e in R^5; the vectors Psi (0, e_j) have no row coordinates.
-/

/-! # Symmetry exact any dim: form numbers

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.Red PT4.Arith PT4.Nls PT4.Ng

open PT4.Cls (VV gv)

open PT4.Fw (gw)

open PT4.Dim (F5 FF)

open PT4.Dm (pnt)

namespace PT4.Syd.Rw

variable {r : ℕ}

/-- the values of the form at p on the columns -/
def ba (p : ℝ) (e : FF r) : ℝ := e.1 0 + e.1 1 * p + e.1 2 * p ^ 2

def Fv (p : ℝ) (v : VK r) (e : FF r) : ℝ := ba p e + (v.1 * e.1 3 + v.2.1 * e.1 4 + ∑ j, v.2.2 j * e.2 j)

theorem Fv_pnt (p : ℝ) (v : VK r) (e : FF r) : pnt (pt p) (v.1, v.2.1) v.2.2 e = Fv p v e := by
  unfold pnt Fv ba
  rw [LinearMap.coprod_apply, LinearMap.sum_apply]
  have : TL (pt p) (v.1, v.2.1) e.1 = e.1 0 + p * e.1 1 + p ^ 2 * e.1 2 + v.1 * e.1 3 + v.2.1 * e.1 4 := rfl
  rw [this]
  simp only [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]; ring

theorem Fv_add (p : ℝ) (v : VK r) (e e' : FF r) : Fv p v (e + e') = Fv p v e + Fv p v e' := by
  rw [← Fv_pnt, ← Fv_pnt, ← Fv_pnt, map_add]

theorem Fv_smul (p : ℝ) (v : VK r) (k : ℝ) (e : FF r) : Fv p v (k • e) = k * Fv p v e := by
  rw [← Fv_pnt, ← Fv_pnt, map_smul, smul_eq_mul]

/-- the images of the coordinate vectors, as parameters -/
def eu3 : FF r := (u3, 0)

def eu4 : FF r := (u4, 0)

def es (j : Fin r) : FF r := (0, Pi.single j 1)

theorem split (e : FF r) : e = (em ![e.1 0, e.1 1, e.1 2], 0) + (e.1 3 • eu3 + e.1 4 • eu4 + ∑ j, e.2 j • es j) := by
  refine Prod.ext ?_ (funext fun j => ?_)
  · have : (∑ j, e.2 j • (es j : FF r)).1 = 0 := by rw [Prod.fst_sum]; exact Finset.sum_eq_zero fun j _ => by simp [es]
    simp only [Prod.fst_add, this, Prod.smul_fst, eu3, eu4, add_zero]
    ext i; fin_cases i <;> simp [PT4.Nls.em, u3, u4]
  · have : (∑ j, e.2 j • (es j : FF r)).2 = e.2 := by
      rw [Prod.snd_sum]; funext i; simp [es, Finset.sum_apply, Pi.single_apply]
    simp [eu3, eu4, this]

/-- the affine map of the parameters: linear part and constant part -/
noncomputable def Lm (Ψ : FF r →ₗ[ℝ] FF r) (κ : ℝ) : VK r →ₗ[ℝ] VK r where
  toFun v := (κ⁻¹ * (v.1 * (Ψ eu3).1 3 + v.2.1 * (Ψ eu3).1 4 + ∑ j, v.2.2 j * (Ψ eu3).2 j), κ⁻¹ * (v.1 * (Ψ eu4).1 3 + v.2.1 * (Ψ eu4).1 4 + ∑ j, v.2.2 j * (Ψ eu4).2 j),
    fun i => κ⁻¹ * (v.1 * (Ψ (es i)).1 3 + v.2.1 * (Ψ (es i)).1 4 + ∑ j, v.2.2 j * (Ψ (es i)).2 j))
  map_add' v v' := by
    refine Prod.ext ?_ (Prod.ext ?_ (funext fun i => ?_)) <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib] <;> ring
  map_smul' k v := by
    refine Prod.ext ?_ (Prod.ext ?_ (funext fun i => ?_)) <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply] <;> ring

noncomputable def Om (Ψ : FF r →ₗ[ℝ] FF r) (κ p : ℝ) : VK r := (κ⁻¹ * ba p (Ψ eu3), κ⁻¹ * ba p (Ψ eu4), fun i => κ⁻¹ * ba p (Ψ (es i)))

theorem Fv_em (p : ℝ) (v : VK r) (w : Fin 3 → ℝ) : Fv p v (em w, 0) = w 0 + w 1 * p + w 2 * p ^ 2 := by simp [Fv, ba, PT4.Nls.em]

theorem Fv_u3 (p : ℝ) (v : VK r) : Fv p v eu3 = v.1 := by simp [Fv, ba, eu3, u3]

theorem Fv_u4 (p : ℝ) (v : VK r) : Fv p v eu4 = v.2.1 := by simp [Fv, ba, eu4, u4]

theorem Fv_es (p : ℝ) (v : VK r) (j : Fin r) : Fv p v (es j) = v.2.2 j := by simp [Fv, ba, es, Pi.single_apply]

theorem Fv_split (p : ℝ) (v : VK r) (e : FF r) (G : FF r →ₗ[ℝ] ℝ) (h0 : ∀ w, G (em w, 0) = Fv p v (em w, 0)) (h3 : G eu3 = v.1) (h4 : G eu4 = v.2.1) (hs : ∀ j, G (es j) = v.2.2 j) : Fv p v e = G e := by
  have : pnt (pt p) (v.1, v.2.1) v.2.2 e = G e := by
    rw [split e]
    simp only [map_add, map_sum, map_smul, h0, h3, h4, hs, Fv_pnt, Fv_u3, Fv_u4, Fv_es]
  rw [← this, Fv_pnt]

/-- the form after Psi -/
theorem key {Ψ : FF r →ₗ[ℝ] FF r} {κ : ℝ} (κn : κ ≠ 0) (hκ : ∀ w, Ψ (em w, 0) = κ • (em w, 0)) (p : ℝ) (v : VK r) (e : FF r) : Fv p (Lm Ψ κ v + Om Ψ κ p) e = κ⁻¹ * Fv p v (Ψ e) := by
  have := Fv_split p (Lm Ψ κ v + Om Ψ κ p) e (κ⁻¹ • (pnt (pt p) (v.1, v.2.1) v.2.2).comp Ψ) (fun w => ?_) ?_ ?_ fun j => ?_
  · rw [this, LinearMap.smul_apply, LinearMap.comp_apply, Fv_pnt, smul_eq_mul]
  · rw [LinearMap.smul_apply, LinearMap.comp_apply, Fv_pnt, hκ, Fv_smul, Fv_em, Fv_em, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ κn, one_mul]
  · rw [LinearMap.smul_apply, LinearMap.comp_apply, Fv_pnt, smul_eq_mul]
    show κ⁻¹ * (_ + _) = κ⁻¹ * _ + κ⁻¹ * _; ring
  · rw [LinearMap.smul_apply, LinearMap.comp_apply, Fv_pnt, smul_eq_mul]
    show κ⁻¹ * (_ + _) = κ⁻¹ * _ + κ⁻¹ * _; ring
  · rw [LinearMap.smul_apply, LinearMap.comp_apply, Fv_pnt, smul_eq_mul]
    show κ⁻¹ * (_ + _) = κ⁻¹ * _ + κ⁻¹ * _; ring

theorem Fv_ext {p : ℝ} {v v' : VK r} (h : ∀ e, Fv p v e = Fv p v' e) : v = v' := by
  refine Prod.ext ?_ (Prod.ext ?_ (funext fun j => ?_))
  · have := h eu3; rwa [Fv_u3, Fv_u3] at this
  · have := h eu4; rwa [Fv_u4, Fv_u4] at this
  · have := h (es j); rwa [Fv_es, Fv_es] at this

/-- a function of degree 1 that is >= 0 at (q, q^2), q = 0..M, is >= 0 on the polygon -/
theorem poly_nonneg {M : ℕ} {a b c : ℝ} (h : ∀ q : ℕ, q ≤ M → 0 ≤ a + b * q + c * (q : ℝ) ^ 2) {y1 y2 : ℝ} (hM : 2 ≤ M) (hy : InB M y1 y2) : 0 ≤ a + b * y1 + c * y2 := by
  obtain ⟨b1, b2⟩ := hy.bd hM
  have m0 : (0 : ℝ) < M := by have : (2 : ℝ) ≤ M := by exact_mod_cast hM
                              linarith
  rcases le_total 0 c with c0 | c0
  · obtain ⟨s, s1, s2, s3⟩ : ∃ s : ℕ, s < M ∧ (s : ℝ) ≤ y1 ∧ y1 ≤ s + 1 := by
      rcases b2.lt_or_eq with q | q
      · exact ⟨⌊y1⌋₊, by have := (Nat.floor_le b1).trans_lt q; exact_mod_cast this, Nat.floor_le b1, (Nat.lt_floor_add_one y1).le⟩
      · refine ⟨M - 1, by omega, ?_, ?_⟩ <;> rw [Nat.cast_sub (by omega)] <;> push_cast <;> linarith
    have k := hy.1 s s1
    have p := h s s1.le
    have q := h (s + 1) s1
    push_cast at q
    have e1 := mul_le_mul_of_nonneg_left k c0
    have e2 := mul_nonneg (sub_nonneg.2 s3) p
    have e3 := mul_nonneg (sub_nonneg.2 s2) q
    nlinarith
  · have k := hy.2
    have p := h 0 (by omega)
    have q := h M le_rfl
    have e1 := mul_le_mul_of_nonpos_left k c0
    push_cast at p
    have e2 := mul_nonneg (sub_nonneg.2 b2) p
    have e3 := mul_nonneg b1 q
    have : 0 ≤ (M : ℝ) * (a + b * y1 + c * (M * y1)) := by nlinarith
    have := nonneg_of_mul_nonneg_right this m0
    linarith

/-- the form is >= 0 for each parameter in K, if it is so at the vertices -/
theorem Fv_nonneg {M : ℕ} (hM : 2 ≤ M) {p : ℝ} {e : FF r} (h : ∀ q : ℕ, q ≤ M → ∀ S : Finset (Fin r), 0 ≤ Fv p ((q : ℝ), (q : ℝ) ^ 2, fun j => if j ∈ S then 1 else 0) e) {v : VK r} (hv : KK M v) : 0 ≤ Fv p v e := by
  classical
  let S : Finset (Fin r) := Finset.univ.filter fun j => e.2 j < 0
  have le : ∑ j, (if j ∈ S then (1 : ℝ) else 0) * e.2 j ≤ ∑ j, v.2.2 j * e.2 j := Finset.sum_le_sum fun j _ => by
    obtain ⟨a, b⟩ := hv.2 j
    by_cases q : e.2 j < 0
    · rw [ite_eq_left (by simp [S, q])]; nlinarith
    · rw [ite_eq_right (by simp [S, q])]; rw [zero_mul]; exact mul_nonneg a (not_lt.1 q)
  have := poly_nonneg (a := ba p e + ∑ j, (if j ∈ S then (1 : ℝ) else 0) * e.2 j) (b := e.1 3) (c := e.1 4) (fun q hq => by
    have := h q hq S
    unfold Fv at this
    linarith) hM hv.1
  unfold Fv
  linarith

theorem inb_rows {M1 : ℕ} {y1 y2 : ℝ} (key : ∀ r : ZMod (mm M1), 0 ≤ side (mm M1) (fun k => (k : ℝ)) r.val 0 + side (mm M1) (fun k => (k : ℝ)) r.val 1 * y1 + side (mm M1) (fun k => (k : ℝ)) r.val 2 * y2) : InB (M1 + 100) y1 y2 := by
  constructor
  · intro r hr
    have k := key ((r : ℕ) : ZMod (mm M1))
    rw [ZMod.val_cast_of_lt (by simp only [mm]; omega)] at k
    unfold side at k
    rw [ite_eq_left (by simp only [mm]; omega)] at k
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at k
    push_cast at k
    linarith
  · have k := key ((M1 + 100 : ℕ) : ZMod (mm M1))
    rw [ZMod.val_cast_of_lt (by simp only [mm]; omega)] at k
    unfold side at k
    rw [ite_eq_right (by simp only [mm]; omega)] at k
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at k
    push_cast at k ⊢
    linarith

end PT4.Syd.Rw
