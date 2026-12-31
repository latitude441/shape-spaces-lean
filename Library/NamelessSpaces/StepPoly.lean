/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

The polygon has the vertices (x_i, x_i^2) for numbers x_0 < x_1 < .. < x_(n-1), n >= 3. The side i joins the vertices i and i + 1, and the last side joins the last vertex and the first one. The value of the side i at the vertex k is (x_k - x_i)(x_k - x_(i+1)), with the sign changed for the last side.
sd_vt_nonneg and sd_vt_zero. No number x_k is strictly between x_i and x_(i+1), and all are between x_0 and x_(n-1). So the value is >= 0, and it is 0 for k = i and k = i + 1 only.
on_side. On the line of a side the two sides next to it bound the point from both ends. So a point of the polygon on this line is between the two vertices.
inside and two_sides. An affine function that is >= 0 at both ends of a side and 0 at an inner point is 0 at both ends, and only the side itself has this property. So two different sides meet in the polygon at a vertex only.
vt_ext. A vertex is on two sides. If it is inside a segment in the polygon, both sides are 0 at both ends of the segment, so the ends are equal to the vertex.

=== STATEMENTS
* sd_vt_zero : A side is 0 at a vertex if and only if the vertex is one of its two ends.
* on_side : A point of the polygon at which a side is 0 is on the segment between the two ends of this side.
* two_sides : A point of the polygon at which two different sides are 0 is a vertex.
* vt_ext : Each vertex is an extreme point of the polygon.
-/

/-! # Nameless spaces: step poly

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PL.N2.Ex

open scoped Classical

/-- a list `x` of `n` numbers; the sides of the polygon with the vertices `(x_i, x_i²)` are named by `i`: side `i` joins the vertices `i` and `i + 1`, and the last one joins the last and the first vertex.
As a function on the plane, `≥ 0` on the polygon -/
noncomputable def sd {n : ℕ} [NeZero n] (x : Fin n → ℝ) (i : Fin n) (p : ℝ × ℝ) : ℝ :=
  (if i + 1 = 0 then -1 else 1) * (p.2 - (x i + x (i + 1)) * p.1 + x i * x (i + 1))

/-- the vertex number `k` -/
def vt {n : ℕ} (x : Fin n → ℝ) (k : Fin n) : ℝ × ℝ := (x k, x k ^ 2)

/-- the polygon -/
def Pg {n : ℕ} [NeZero n] (x : Fin n → ℝ) : Set (ℝ × ℝ) := {p | ∀ i, 0 ≤ sd x i p}

section

variable {n : ℕ} [NeZero n] {x : Fin n → ℝ}

theorem sd_comb (i : Fin n) {a b : ℝ} (h : a + b = 1) (p q : ℝ × ℝ) : sd x i (a • p + b • q) = a * sd x i p + b * sd x i q := by
  obtain rfl : b = 1 - a := by linarith
  simp only [sd, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem sd_vt (i k : Fin n) : sd x i (vt x k) = (if i + 1 = 0 then -1 else 1) * ((x k - x i) * (x k - x (i + 1))) := by
  simp only [sd, vt]; ring

theorem val1 {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (1 : Fin n).val = 1 := by
  have : (1 : Fin n).val = 1 % n := rfl
  rw [this, Nat.mod_eq_of_lt (by omega)]

theorem succ_val {i : Fin n} (h : i + 1 ≠ 0) (hn : 3 ≤ n) : (i + 1).val = i.val + 1 := by
  have h1 : (1 : Fin n).val = 1 := val1 hn
  have h2 := Fin.val_add i 1
  rw [h1] at h2
  have := i.2
  rcases Nat.lt_or_ge (i.val + 1) n with q | q
  · rw [h2, Nat.mod_eq_of_lt q]
  · exfalso; apply h; ext
    rw [h2, show i.val + 1 = n by omega, Nat.mod_self]; simp

theorem last_val {i : Fin n} (h : i + 1 = 0) (hn : 3 ≤ n) : i.val = n - 1 := by
  have h1 : (1 : Fin n).val = 1 := val1 hn
  have h2 := Fin.val_add i 1
  rw [h1, h] at h2
  have := i.2
  by_contra q
  rw [Nat.mod_eq_of_lt (by omega)] at h2
  simp at h2

variable (hx : StrictMono x) (hn : 3 ≤ n)

include hx hn

theorem sd_vt_nonneg (i k : Fin n) : 0 ≤ sd x i (vt x k) := by
  rw [sd_vt]
  split_ifs with h
  · have a := hx.monotone (show k ≤ i from Fin.le_def.2 (by have := last_val h hn; omega))
    have b := hx.monotone (show i + 1 ≤ k by rw [h]; exact Fin.zero_le _)
    nlinarith
  · rw [one_mul]
    have s := succ_val h hn
    rcases le_or_gt k i with q | q
    · have a := hx.monotone q
      have b := hx.monotone (show k ≤ i + 1 from Fin.le_def.2 (by have := Fin.le_def.1 q; omega))
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have a := hx.monotone q.le
      have b := hx.monotone (show i + 1 ≤ k from Fin.le_def.2 (by have := Fin.lt_def.1 q; omega))
      exact mul_nonneg (by linarith) (by linarith)

theorem sd_vt_zero (i k : Fin n) : sd x i (vt x k) = 0 ↔ k = i ∨ k = i + 1 := by
  rw [sd_vt, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, hx.injective.eq_iff, hx.injective.eq_iff]
  constructor
  · rintro (h | h)
    · split_ifs at h <;> norm_num at h
    · exact h
  · exact Or.inr

theorem vt_mem (k : Fin n) : vt x k ∈ Pg x := fun i => sd_vt_nonneg hx hn i k

omit hx in
theorem one_ne : (1 : Fin n) ≠ 0 := fun h => by
  have := congrArg Fin.val h
  rw [val1 hn] at this; simp at this

omit hx in
theorem two_ne : (1 : Fin n) + 1 ≠ 0 := fun h => by
  have h1 : (1 : Fin n).val = 1 := val1 hn
  have := last_val h hn; omega

/-- the points of the polygon on the side `i` -/
theorem on_side {i : Fin n} {p : ℝ × ℝ} (hp : p ∈ Pg x) (h : sd x i p = 0) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = (1 - t) • vt x i + t • vt x (i + 1) := by
  have ne : x (i + 1) - x i ≠ 0 := fun q => one_ne hn (by simpa using hx.injective (sub_eq_zero.1 q))
  have hl : p.2 = (x i + x (i + 1)) * p.1 - x i * x (i + 1) := by
    unfold sd at h
    have := (mul_eq_zero.1 h).resolve_left (by split_ifs <;> norm_num)
    linarith
  have hp' : p = (1 - (p.1 - x i) / (x (i + 1) - x i)) • vt x i + ((p.1 - x i) / (x (i + 1) - x i)) • vt x (i + 1) := by
    ext
    · simp only [vt, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp; ring
    · simp only [vt, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; rw [hl]; field_simp; ring
  set t := (p.1 - x i) / (x (i + 1) - x i) with ht
  have cz : ∀ j, sd x j p = (1 - t) * sd x j (vt x i) + t * sd x j (vt x (i + 1)) := fun j => by rw [hp', sd_comb j (by ring)]
  refine ⟨t, ?_, ?_, hp'⟩
  · have h1 := cz (i - 1)
    rw [(sd_vt_zero hx hn (i - 1) i).2 (Or.inr (by abel)), mul_zero, zero_add] at h1
    have h2 : 0 < sd x (i - 1) (vt x (i + 1)) := lt_of_le_of_ne (sd_vt_nonneg hx hn _ _) fun q => by
      rcases (sd_vt_zero hx hn _ _).1 q.symm with r | r
      · exact two_ne hn (by have := congrArg (fun k => k - i + 1) r; simpa [add_comm, add_left_comm, sub_eq_add_neg] using this)
      · exact one_ne hn (by simpa using r)
    exact nonneg_of_mul_nonneg_left (h1 ▸ hp _) h2
  · have h1 := cz (i + 1)
    rw [(sd_vt_zero hx hn (i + 1) (i + 1)).2 (Or.inl rfl), mul_zero, add_zero] at h1
    have h2 : 0 < sd x (i + 1) (vt x i) := lt_of_le_of_ne (sd_vt_nonneg hx hn _ _) fun q => by
      rcases (sd_vt_zero hx hn _ _).1 q.symm with r | r
      · exact one_ne hn (by simpa using r.symm)
      · exact two_ne hn (by rw [add_assoc] at r; simpa using r.symm)
    have := nonneg_of_mul_nonneg_left (h1 ▸ hp _) h2
    linarith

/-- inside the side `i` no other side vanishes -/
theorem inside {i j : Fin n} {t : ℝ} (t0 : 0 < t) (t1 : t < 1) (h : sd x j ((1 - t) • vt x i + t • vt x (i + 1)) = 0) : j = i := by
  rw [sd_comb j (by ring)] at h
  have a := sd_vt_nonneg hx hn j i
  have b := sd_vt_nonneg hx hn j (i + 1)
  have a' : sd x j (vt x i) = 0 := by nlinarith [mul_nonneg t0.le b]
  have b' : sd x j (vt x (i + 1)) = 0 := by nlinarith [mul_nonneg (sub_nonneg.2 t1.le) a]
  rcases (sd_vt_zero hx hn _ _).1 a' with q | q
  · exact q.symm
  · rcases (sd_vt_zero hx hn _ _).1 b' with r | r
    · exfalso; rw [← r] at q; exact two_ne hn (by rw [add_assoc] at q; simpa using q.symm)
    · exact (add_right_cancel r).symm

/-- at most two sides vanish at a point; two only at a vertex -/
theorem two_sides {i j : Fin n} (ij : i ≠ j) {p : ℝ × ℝ} (hp : p ∈ Pg x) (hi : sd x i p = 0) (hj : sd x j p = 0) : ∃ k, p = vt x k := by
  obtain ⟨t, t0, t1, rfl⟩ := on_side hx hn hp hi
  rcases t0.eq_or_lt with rfl | t0
  · exact ⟨i, by simp⟩
  · rcases t1.eq_or_lt with rfl | t1
    · exact ⟨i + 1, by simp⟩
    · exact absurd (inside hx hn t0 t1 hj).symm ij

omit hn in
theorem vt_inj {k l : Fin n} (h : vt x k = vt x l) : k = l := hx.injective (congrArg Prod.fst h)

/-- a vertex is an extreme point, in the form that is needed -/
theorem vt_ext {k : Fin n} {p q : ℝ × ℝ} (hp : p ∈ Pg x) (hq : q ∈ Pg x) {a b : ℝ} (a0 : 0 < a) (b0 : 0 < b) (ab : a + b = 1) (h : a • p + b • q = vt x k) : p = vt x k := by
  have z : ∀ i, sd x i (vt x k) = 0 → sd x i p = 0 := fun i hi => by
    rw [← h, sd_comb i ab] at hi
    nlinarith [mul_nonneg a0.le (hp i), mul_nonneg b0.le (hq i), hp i]
  have z1 := z k ((sd_vt_zero hx hn _ _).2 (Or.inl rfl))
  have z2 := z (k - 1) ((sd_vt_zero hx hn _ _).2 (Or.inr (by abel)))
  have ne : k ≠ k - 1 := fun q => one_ne hn (by have := congrArg (fun u => u - k + 1) q; simpa [sub_eq_add_neg, add_comm, add_left_comm] using this)
  obtain ⟨l, rfl⟩ := two_sides hx hn ne hp z1 z2
  rcases (sd_vt_zero hx hn _ _).1 z1 with r | r
  · rw [r]
  · rcases (sd_vt_zero hx hn _ _).1 z2 with s | s
    · exfalso; rw [r] at s; exact two_ne hn (by have := congrArg (fun u => u - k + 1) s; simpa [add_comm, add_left_comm, sub_eq_add_neg] using this)
    · rw [s, sub_add_cancel]

end

end PL.N2.Ex
