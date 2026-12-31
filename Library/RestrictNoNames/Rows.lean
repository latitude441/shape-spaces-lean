/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Classes.NlPlane

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The affine maps of the plane that carry the polygon with the vertices (r, r^2), r = 0, .., M, onto itself are the identity and the reflection r -> M - r (M >= 4).
`InB M y`: y satisfies the inequalities of the M+1 sides. (1) `poly_pos`: an affine function that is > 0 at all vertices is > 0 on the polygon: y lies between the lower chain and the chord from 0 to M, and in each case the function is at least a mean of two values at vertices. (2) `vert`: y2 - 2 q y1 + q^2 >= 0 on the polygon, and it is 0 only at the vertex q. (3) `sym_rows`: let A carry the vertices into the polygon and let each vertex q be A y with y in the polygon. If no A(r, r^2) were the vertex q, the function of (2) after A would be > 0 at all vertices, so at y, false. So A permutes the vertices, r -> t(r) = a0 + a1 r + a2 r^2, and t(r)^2 is a polynomial of degree 2 in r at 5 places, so a2 = 0; a1 is an integer, not 0, and 0 <= a0, a0 + a1 M <= M give a1 = 1 or -1.

Notes on the statements. Real numbers only.

=== STATEMENTS
* InB, sym_rows : Let M >= 4 and let B be the polygon with the vertices (r, r^2), r = 0, .., M, given by the inequalities of its sides (`InB`). If an affine map of the plane carries each vertex into B, and each vertex is the image of a point of B, then (`sym_rows`) the map is the identity or the map of the reflection r -> M - r.
-/

/-! # Restrict no names: rows

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Nls

namespace PT4.Ng

/-- the inequalities of the sides of the polygon with the vertices (r, r^2), r = 0, .., M -/
def InB (M : ℕ) (y1 y2 : ℝ) : Prop := (∀ r : ℕ, r < M → (2 * (r : ℝ) + 1) * y1 - r * (r + 1) ≤ y2) ∧ y2 ≤ M * y1

theorem InB.bd {M : ℕ} (hM : 2 ≤ M) {y1 y2 : ℝ} (h : InB M y1 y2) : 0 ≤ y1 ∧ y1 ≤ M := by
  have m2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have a := h.1 0 (by omega)
  have b := h.1 (M - 1) (by omega)
  rw [Nat.cast_sub (by omega)] at b
  push_cast at a b
  have c := h.2
  constructor
  · by_contra k
    nlinarith [mul_pos (show (0 : ℝ) < M - 1 by linarith) (neg_pos.2 (not_le.1 k))]
  · by_contra k
    nlinarith [mul_pos (show (0 : ℝ) < M - 1 by linarith) (sub_pos.2 (not_le.1 k))]

theorem poly_pos {M : ℕ} (hM : 2 ≤ M) {y1 y2 : ℝ} (h : InB M y1 y2) {g0 g1 g2 : ℝ} (hg : ∀ r : ℕ, r ≤ M → 0 < g0 + g1 * r + g2 * (r : ℝ) ^ 2) : 0 < g0 + g1 * y1 + g2 * y2 := by
  obtain ⟨b0, b1⟩ := h.bd hM
  have m2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  rcases le_or_gt 0 g2 with s | s
  · obtain ⟨r, hr, l1, l2⟩ : ∃ r : ℕ, r < M ∧ (r : ℝ) ≤ y1 ∧ y1 ≤ r + 1 := by
      rcases b1.lt_or_eq with q | q
      · have f1 := Nat.floor_le b0
        have f2 := Nat.lt_floor_add_one y1
        exact ⟨⌊y1⌋₊, by exact_mod_cast f1.trans_lt q, f1, f2.le⟩
      · refine ⟨M - 1, by omega, ?_, ?_⟩ <;> rw [Nat.cast_sub (by omega), q] <;> push_cast <;> linarith
    have e := mul_le_mul_of_nonneg_left (h.1 r hr) s
    have p := hg r (by omega)
    have p' := hg (r + 1) (by omega)
    push_cast at p'
    have k : 0 < (r + 1 - y1) * (g0 + g1 * r + g2 * (r : ℝ) ^ 2) + (y1 - r) * (g0 + g1 * (r + 1) + g2 * ((r : ℝ) + 1) ^ 2) := by
      rcases l1.lt_or_eq with q | q
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) p.le) (mul_pos (by linarith) p')
      · rw [← q]; simp only [add_sub_cancel_left, one_mul, sub_self, zero_mul, add_zero]; exact p
    nlinarith
  · have e := mul_le_mul_of_nonpos_left h.2 s.le
    have p := hg 0 (by omega)
    have p' := hg M le_rfl
    push_cast at p
    have k : 0 < (M - y1) * (g0 + g1 * 0 + g2 * (0 : ℝ) ^ 2) + y1 * (g0 + g1 * M + g2 * (M : ℝ) ^ 2) := by
      rcases b1.lt_or_eq with q | q
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) p) (mul_nonneg b0 p'.le)
      · rw [q]; simp only [sub_self, zero_mul, zero_add]; exact mul_pos (by linarith) p'
    have k' : 0 < (M : ℝ) * (g0 + g1 * y1 + g2 * (M * y1)) := by nlinarith
    have := (mul_pos_iff_of_pos_left (by linarith : (0 : ℝ) < M)).1 k'
    linarith

theorem vert {M : ℕ} (hM : 2 ≤ M) {y1 y2 : ℝ} (h : InB M y1 y2) {q : ℕ} (hq : q ≤ M) : 0 ≤ y2 - 2 * q * y1 + (q : ℝ) ^ 2 ∧ (y2 - 2 * q * y1 + (q : ℝ) ^ 2 = 0 → y1 = q ∧ y2 = (q : ℝ) ^ 2) := by
  obtain ⟨b0, b1⟩ := h.bd hM
  have m2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  rcases Nat.eq_zero_or_pos q with z | z
  · subst z
    have a := h.1 0 (by omega)
    push_cast at a ⊢
    exact ⟨by linarith, fun e => ⟨by linarith, by linarith⟩⟩
  have c := h.1 (q - 1) (by omega)
  rw [Nat.cast_sub (by omega)] at c
  push_cast at c
  rcases hq.lt_or_eq with w | w
  · have a := h.1 q w
    exact ⟨by nlinarith, fun e => by
      have e1 : y1 = q := by nlinarith
      exact ⟨e1, by rw [e1] at e; linarith⟩⟩
  · subst w
    exact ⟨by nlinarith, fun e => by
      have u := h.2
      have e1 : y1 = q := le_antisymm b1 (by nlinarith)
      exact ⟨e1, by rw [e1] at e; linarith⟩⟩

theorem sym_rows {M : ℕ} (hM : 4 ≤ M) {a0 a1 a2 b0 b1 b2 : ℝ} (h1 : ∀ r : ℕ, r ≤ M → InB M (a0 + a1 * r + a2 * (r : ℝ) ^ 2) (b0 + b1 * r + b2 * (r : ℝ) ^ 2))
    (h2 : ∀ q : ℕ, q ≤ M → ∃ y1 y2, InB M y1 y2 ∧ a0 + a1 * y1 + a2 * y2 = q ∧ b0 + b1 * y1 + b2 * y2 = (q : ℝ) ^ 2) :
    (a0 = 0 ∧ a1 = 1 ∧ a2 = 0 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 1) ∨ (a0 = M ∧ a1 = -1 ∧ a2 = 0 ∧ b0 = (M : ℝ) ^ 2 ∧ b1 = -2 * M ∧ b2 = 1) := by
  have m2 : (4 : ℝ) ≤ M := by exact_mod_cast hM
  have su : ∀ q : ℕ, q ≤ M → ∃ r : ℕ, r ≤ M ∧ a0 + a1 * r + a2 * (r : ℝ) ^ 2 = q ∧ b0 + b1 * r + b2 * (r : ℝ) ^ 2 = (q : ℝ) ^ 2 := by
    intro q hq
    by_contra k
    push Not at k
    obtain ⟨y1, y2, i, e1, e2⟩ := h2 q hq
    have := poly_pos (by omega) i (g0 := b0 - 2 * q * a0 + (q : ℝ) ^ 2) (g1 := b1 - 2 * q * a1) (g2 := b2 - 2 * q * a2) (fun r hr => by
      obtain ⟨v1, v2⟩ := vert (by omega) (h1 r hr) hq
      have ne : b0 + b1 * r + b2 * (r : ℝ) ^ 2 - 2 * q * (a0 + a1 * r + a2 * (r : ℝ) ^ 2) + (q : ℝ) ^ 2 ≠ 0 := fun z => k r hr (v2 z).1 (v2 z).2
      have := lt_of_le_of_ne v1 ne.symm
      linarith)
    have e : (b0 - 2 * q * a0 + (q : ℝ) ^ 2) + (b1 - 2 * q * a1) * y1 + (b2 - 2 * q * a2) * y2 = 0 := by linear_combination e2 - 2 * q * e1
    linarith
  -- a permutation of the vertices
  choose ρ r1 r2 r3 using fun q : Fin (M + 1) => su q (Nat.lt_succ_iff.1 q.2)
  let f : Fin (M + 1) → Fin (M + 1) := fun q => ⟨ρ q, Nat.lt_succ_iff.2 (r1 q)⟩
  have fi : Function.Injective f := fun q q' e => by
    have e' : ρ q = ρ q' := congrArg Fin.val e
    have a := r2 q
    rw [e', r2 q'] at a
    exact Fin.ext (by exact_mod_cast a.symm)
  have fs := Finite.surjective_of_injective fi
  have too : ∀ r : ℕ, r ≤ M → ∃ q : ℕ, q ≤ M ∧ a0 + a1 * r + a2 * (r : ℝ) ^ 2 = q ∧ b0 + b1 * r + b2 * (r : ℝ) ^ 2 = (q : ℝ) ^ 2 := fun r hr => by
    obtain ⟨q, hq⟩ := fs ⟨r, Nat.lt_succ_iff.2 hr⟩
    have e : ρ q = r := congrArg Fin.val hq
    exact ⟨q, Nat.lt_succ_iff.1 q.2, by rw [← e]; exact r2 q, by rw [← e]; exact r3 q⟩
  obtain ⟨p4, -, p2, p1, p0⟩ := quart (a4 := a2 ^ 2) (a3 := 2 * a1 * a2) (a2 := a1 ^ 2 + 2 * a0 * a2 - b2) (a1 := 2 * a0 * a1 - b1) (a0 := a0 ^ 2 - b0)
    ((Finset.range (M + 1)).image fun r : ℕ => (r : ℝ)) (by rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]; omega) (fun x hx => by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨q, -, e1, e2⟩ := too r (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr))
      rw [← e1] at e2
      linear_combination -e2)
  have a2z : a2 = 0 := by simpa using p4
  subst a2z
  obtain ⟨q0, l0, s0, -⟩ := too 0 (by omega)
  obtain ⟨q1, l1, s1, -⟩ := too 1 (by omega)
  obtain ⟨qM, lM, sM, -⟩ := too M le_rfl
  push_cast at s0 s1
  have l0' : (q0 : ℝ) ≤ M := by exact_mod_cast l0
  have lM' : (qM : ℝ) ≤ M := by exact_mod_cast lM
  have n0 : (0 : ℝ) ≤ q0 := Nat.cast_nonneg _
  have nM : (0 : ℝ) ≤ qM := Nat.cast_nonneg _
  have ne : a1 ≠ 0 := by
    rintro rfl
    obtain ⟨r, -, u, -⟩ := su 0 (by omega)
    obtain ⟨r', -, u', -⟩ := su 1 (by omega)
    push_cast at u u'
    linarith
  have ez : a1 = (((q1 : ℤ) - q0 : ℤ) : ℝ) := by push_cast; linarith
  generalize (q1 : ℤ) - q0 = z at ez
  have zn : z ≠ 0 := fun e => ne (by rw [ez, e]; simp)
  rcases lt_or_gt_of_ne zn with s | s
  · right
    have s' : a1 ≤ -1 := by rw [ez]; exact_mod_cast (by omega : z ≤ -1)
    have e1 : a1 = -1 := by nlinarith
    have e0 : a0 = M := by rw [e1] at sM; linarith
    exact ⟨e0, e1, rfl, by rw [e0] at p0; linarith, by rw [e0, e1] at p1; linarith, by rw [e1] at p2; linarith⟩
  · left
    have s' : 1 ≤ a1 := by rw [ez]; exact_mod_cast (by omega : 1 ≤ z)
    have e1 : a1 = 1 := by nlinarith
    have e0 : a0 = 0 := by rw [e1] at sM; linarith
    exact ⟨e0, e1, rfl, by rw [e0] at p0; linarith, by rw [e0, e1] at p1; linarith, by rw [e1] at p2; linarith⟩

end PT4.Ng
