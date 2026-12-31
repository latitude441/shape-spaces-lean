/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetK.Hull

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE LOCALITY OF THE FURTHER CAPS W. W is a cap that is < 0 at a cell of a box and >= 0 at the cells on the border of the box. Then W is > 0 at each cell outside of the box, and each point of A x B at which W is <= 0 is in the product of the two polygons of the box.
W(x,z) = f(x) + g(z) - rho with convex squares f, g. Let W(x0,z0) < 0 in the box [a,b] x [c,d]. As W(a,z0), W(b,z0) >= 0, f(a), f(b) > f(x0); so f grows to the left of a and to the right of b, and g in the same way. A cell outside: compare with the next border cell. Let p be in the polygon A and not under the chord from a to b. Then f(p) > f(a) or f(p) > f(b) (f(p) means la(p2 - 2 c p1 + c^2)). So W(p,q) > 0 by the border cells.

Notes on the statements. Elementary. No cited theorem, no table.

=== STATEMENTS
* Bd, pos, region : Let w be a cap with la, mu > 0 that is >= 0 at all border cells of a box and < 0 at some cell of the box (`Bd`).
* above : a point above the chord from a to b
* pg_ell : a square function that is >= 0 at the points of a list is >= 0 on its polygon
-/

/-! # Facet k: loc

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.Red PT4.Arith PT4.Cls

namespace PT4.Fk

/-- growth to the left -/
theorem gl {l c a x0 x : ℝ} (hl : 0 < l) (h : l * (x0 - c) ^ 2 < l * (a - c) ^ 2) (h1 : a < x0) (h2 : x < a) : l * (a - c) ^ 2 < l * (x - c) ^ 2 := by
  have h := (mul_lt_mul_iff_right₀ hl).1 h
  have k : a < c := by
    by_contra q
    have := mul_nonneg (sub_pos.2 h1).le (by linarith : 0 ≤ x0 + a - 2 * c)
    linarith
  refine (mul_lt_mul_iff_right₀ hl).2 ?_
  have := mul_pos (sub_pos.2 h2) (by linarith : 0 < 2 * c - x - a)
  linarith

/-- growth to the right -/
theorem gr {l c b x0 x : ℝ} (hl : 0 < l) (h : l * (x0 - c) ^ 2 < l * (b - c) ^ 2) (h1 : x0 < b) (h2 : b < x) : l * (b - c) ^ 2 < l * (x - c) ^ 2 := by
  have e : ∀ y, l * (-y - -c) ^ 2 = l * (y - c) ^ 2 := fun y => by ring
  have := gl (l := l) (c := -c) (a := -b) (x0 := -x0) (x := -x) hl (by rw [e, e]; exact h) (by linarith) (by linarith)
  rwa [e, e] at this

/-- a point above the chord from a to b -/
theorem above {l c a b x0 p1 p2 : ℝ} (hl : 0 < l) (ha : l * (x0 - c) ^ 2 < l * (a - c) ^ 2) (hb : l * (x0 - c) ^ 2 < l * (b - c) ^ 2) (h1 : a < x0) (h2 : x0 < b) (hp : p1 ^ 2 ≤ p2) :
    0 ≤ -p2 + (b + a) * p1 - b * a ∨ l * (a - c) ^ 2 < l * (p2 - 2 * c * p1 + c ^ 2) ∨ l * (b - c) ^ 2 < l * (p2 - 2 * c * p1 + c ^ 2) := by
  by_contra hc
  push Not at hc
  obtain ⟨k0, k1, k2⟩ := hc
  have low : l * (p1 - c) ^ 2 ≤ l * (p2 - 2 * c * p1 + c ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) hl.le
  have x1 : a ≤ p1 := by
    by_contra q
    have := gl hl ha h1 (not_le.1 q); linarith
  have x2 : p1 ≤ b := by
    by_contra q
    have := gr hl hb h2 (not_le.1 q); linarith
  have m1 := mul_le_mul_of_nonneg_left k1 (sub_nonneg.2 x2)
  have m2 := mul_le_mul_of_nonneg_left k2 (sub_nonneg.2 x1)
  have m3 := mul_pos (mul_pos hl (by linarith : 0 < b - a)) (neg_pos.2 k0)
  linarith

/-- a square function that is >= 0 at the points of a list is >= 0 on its polygon -/
theorem pg_ell {n : ℕ} {f : ℕ → ℝ} (hf : Inc1 n f) (hn : 3 ≤ n) {p : ℝ × ℝ} (h : PG n f p) {l c r : ℝ} (ha : ∀ t < n, 0 ≤ l * (f t - c) ^ 2 + r) : 0 ≤ l * (p.2 - 2 * c * p.1 + c ^ 2) + r := by
  have := pg_conv hf hn h (l * c ^ 2 + r) (-2 * l * c) l fun t ht => by have := ha t ht; linarith
  linarith

theorem pg_sq {n : ℕ} {f : ℕ → ℝ} (hf : Inc1 n f) (hn : 3 ≤ n) {p : ℝ × ℝ} (h : PG n f p) : p.1 ^ 2 ≤ p.2 := by
  obtain ⟨t, a, -, a0, a1, e1, e2⟩ := pg_chord hf hn h
  refine le_trans ?_ e2
  rw [e1]
  have := mul_nonneg (mul_nonneg a0 (by linarith : 0 ≤ 1 - a)) (sq_nonneg (f t - f (t + 1)))
  linarith

/-- the polygon of consecutive columns -/
theorem pg_sub {n nb t0 : ℕ} {f fb : ℕ → ℝ} (h1 : t0 + nb ≤ n) (h2 : 2 ≤ nb) (e : ∀ t < nb, f (t0 + t) = fb t) {p : ℝ × ℝ} (h : PG n f p) (hc : 0 ≤ -p.2 + (fb (nb - 1) + fb 0) * p.1 - fb (nb - 1) * fb 0) : PG nb fb p := by
  intro t ht
  by_cases q : t + 1 < nb
  · have := h (t0 + t) (by omega)
    rw [sv_reg (by omega), add_assoc, e t ht, e (t + 1) q] at this
    rwa [sv_reg q]
  · obtain rfl : t = nb - 1 := by omega
    rwa [sv_cl q]

section

variable {nb mb : ℕ} {fb gb : ℕ → ℝ} {w : Ell}

/-- W on the border of the box and at one hole cell in it -/
structure Bd (nb mb : ℕ) (fb gb : ℕ → ℝ) (w : Ell) : Prop where
  hn : 3 ≤ nb
  hm : 3 ≤ mb
  hf : Inc1 nb fb
  hg : Inc1 mb gb
  la : 0 < w.la
  mu : 0 < w.mu
  b1 : ∀ t < nb, 0 ≤ w.F (fb t) (gb 0) ∧ 0 ≤ w.F (fb t) (gb (mb - 1))
  b2 : ∀ r < mb, 0 ≤ w.F (fb 0) (gb r) ∧ 0 ≤ w.F (fb (nb - 1)) (gb r)
  ho : ∃ t r, t < nb ∧ r < mb ∧ w.F (fb t) (gb r) < 0

theorem Bd.core (B : Bd nb mb fb gb w) : ∃ x0 z0 : ℝ, fb 0 < x0 ∧ x0 < fb (nb - 1) ∧ gb 0 < z0 ∧ z0 < gb (mb - 1) ∧ w.la * (x0 - w.c) ^ 2 < w.la * (fb 0 - w.c) ^ 2 ∧ w.la * (x0 - w.c) ^ 2 < w.la * (fb (nb - 1) - w.c) ^ 2 ∧
    w.mu * (z0 - w.d) ^ 2 < w.mu * (gb 0 - w.d) ^ 2 ∧ w.mu * (z0 - w.d) ^ 2 < w.mu * (gb (mb - 1) - w.d) ^ 2 := by
  obtain ⟨t, r, ht, hr, h⟩ := B.ho
  have hn := B.hn; have hm := B.hm
  have a1 := (B.b1 t ht).1; have a2 := (B.b1 t ht).2; have a3 := (B.b2 r hr).1; have a4 := (B.b2 r hr).2
  have t0 : 0 < t := Nat.pos_of_ne_zero fun e => by rw [e] at h; linarith
  have t1 : t < nb - 1 := lt_of_le_of_ne (by omega) fun e => by rw [e] at h; linarith
  have r0 : 0 < r := Nat.pos_of_ne_zero fun e => by rw [e] at h; linarith
  have r1 : r < mb - 1 := lt_of_le_of_ne (by omega) fun e => by rw [e] at h; linarith
  simp only [Ell.F] at h a1 a2 a3 a4
  exact ⟨fb t, gb r, B.hf _ _ t0 ht, B.hf _ _ t1 (by omega), B.hg _ _ r0 hr, B.hg _ _ r1 (by omega), by linarith, by linarith, by linarith, by linarith⟩

/-- W is > 0 outside of the box -/
theorem Bd.pos (B : Bd nb mb fb gb w) {x z : ℝ} (hx : (∃ t < nb, x = fb t) ∨ x < fb 0 ∨ fb (nb - 1) < x) (hz : (∃ r < mb, z = gb r) ∨ z < gb 0 ∨ gb (mb - 1) < z)
    (h : (x < fb 0 ∨ fb (nb - 1) < x) ∨ z < gb 0 ∨ gb (mb - 1) < z) : 0 < w.F x z := by
  obtain ⟨x0, z0, a1, a2, a3, a4, b1, b2, b3, b4⟩ := B.core
  have hn := B.hn; have hm := B.hm
  have X : (x < fb 0 ∨ fb (nb - 1) < x) → ∃ t, (t = 0 ∨ t = nb - 1) ∧ w.la * (fb t - w.c) ^ 2 < w.la * (x - w.c) ^ 2 := by
    rintro (q | q)
    · exact ⟨0, Or.inl rfl, gl B.la b1 a1 q⟩
    · exact ⟨_, Or.inr rfl, gr B.la b2 a2 q⟩
  have Z : (z < gb 0 ∨ gb (mb - 1) < z) → ∃ r, (r = 0 ∨ r = mb - 1) ∧ w.mu * (gb r - w.d) ^ 2 < w.mu * (z - w.d) ^ 2 := by
    rintro (q | q)
    · exact ⟨0, Or.inl rfl, gl B.mu b3 a3 q⟩
    · exact ⟨_, Or.inr rfl, gr B.mu b4 a4 q⟩
  have c1 : ∀ t r, (t = 0 ∨ t = nb - 1) → r < mb → 0 ≤ w.F (fb t) (gb r) := by
    rintro t r (rfl | rfl) hr
    · exact (B.b2 r hr).1
    · exact (B.b2 r hr).2
  have c2 : ∀ t r, (r = 0 ∨ r = mb - 1) → t < nb → 0 ≤ w.F (fb t) (gb r) := by
    rintro t r (rfl | rfl) ht
    · exact (B.b1 t ht).1
    · exact (B.b1 t ht).2
  by_cases k : x < fb 0 ∨ fb (nb - 1) < x
  · obtain ⟨t, ht, e⟩ := X k
    rcases hz with ⟨r, hr, rfl⟩ | k'
    · have := c1 t r ht hr
      simp only [Ell.F] at this ⊢; linarith
    · obtain ⟨r, hr, e'⟩ := Z k'
      have := c1 t r ht (by omega)
      simp only [Ell.F] at this ⊢; linarith
  · obtain ⟨r, hr, e'⟩ := Z (h.resolve_left k)
    obtain ⟨t, ht, rfl⟩ := hx.resolve_right k
    have := c2 t r hr ht
    simp only [Ell.F] at this ⊢; linarith

theorem T_ell (w : Ell) (p q : ℝ × ℝ) : T p q w.vec = w.la * (p.2 - 2 * w.c * p.1 + w.c ^ 2) + w.mu * (q.2 - 2 * w.d * q.1 + w.d ^ 2) - w.rho := by
  simp only [T, Ell.vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- THE REGION: W <= 0 at (p,q) only if (p,q) is in the box -/
theorem Bd.region (B : Bd nb mb fb gb w) {n m t0 r0 : ℕ} {f g : ℕ → ℝ} (hf : Inc1 n f) (hn : 3 ≤ n) (hg : Inc1 m g) (hm : 3 ≤ m) (h1 : t0 + nb ≤ n) (h2 : r0 + mb ≤ m) (e1 : ∀ t < nb, f (t0 + t) = fb t) (e2 : ∀ r < mb, g (r0 + r) = gb r)
    {p q : ℝ × ℝ} (hp : PG n f p) (hq : PG m g q) (h : T p q w.vec ≤ 0) : PG nb fb p ∧ PG mb gb q := by
  obtain ⟨x0, z0, a1, a2, a3, a4, b1, b2, b3, b4⟩ := B.core
  have hnb := B.hn; have hmb := B.hm
  rw [T_ell] at h
  have X : PG nb fb p ∨ ∃ t, (t = 0 ∨ t = nb - 1) ∧ w.la * (fb t - w.c) ^ 2 < w.la * (p.2 - 2 * w.c * p.1 + w.c ^ 2) := by
    rcases above B.la b1 b2 a1 a2 (pg_sq hf hn hp) with k | k | k
    · exact Or.inl (pg_sub h1 (by omega) e1 hp k)
    · exact Or.inr ⟨0, Or.inl rfl, k⟩
    · exact Or.inr ⟨_, Or.inr rfl, k⟩
  have Z : PG mb gb q ∨ ∃ r, (r = 0 ∨ r = mb - 1) ∧ w.mu * (gb r - w.d) ^ 2 < w.mu * (q.2 - 2 * w.d * q.1 + w.d ^ 2) := by
    rcases above B.mu b3 b4 a3 a4 (pg_sq hg hm hq) with k | k | k
    · exact Or.inl (pg_sub h2 (by omega) e2 hq k)
    · exact Or.inr ⟨0, Or.inl rfl, k⟩
    · exact Or.inr ⟨_, Or.inr rfl, k⟩
  have c1 : ∀ t r, (t = 0 ∨ t = nb - 1) → r < mb → 0 ≤ w.F (fb t) (gb r) := by
    rintro t r (rfl | rfl) hr
    · exact (B.b2 r hr).1
    · exact (B.b2 r hr).2
  have c2 : ∀ t r, (r = 0 ∨ r = mb - 1) → t < nb → 0 ≤ w.F (fb t) (gb r) := by
    rintro t r (rfl | rfl) ht
    · exact (B.b1 t ht).1
    · exact (B.b1 t ht).2
  simp only [Ell.F] at c1 c2
  rcases X with X | ⟨t, ht, X⟩ <;> rcases Z with Z | ⟨r, hr, Z⟩
  · exact ⟨X, Z⟩
  · exfalso
    have := pg_ell B.hf hnb X (l := w.la) (c := w.c) (r := w.mu * (gb r - w.d) ^ 2 - w.rho) fun t ht => by have := c2 t r hr ht; linarith
    linarith
  · exfalso
    have := pg_ell B.hg hmb Z (l := w.mu) (c := w.d) (r := w.la * (fb t - w.c) ^ 2 - w.rho) fun r hr => by have := c1 t r ht hr; linarith
    linarith
  · exfalso
    have := c1 t r ht (by omega)
    linarith

end

end PT4.Fk
