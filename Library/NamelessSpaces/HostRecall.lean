/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.HostStrong

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the facts on the hosts of the companion paper that Section 4.1 uses. Written from the Lean proof.

arith_low and arith_cells. The caps of the arithmetic are positive for x < 10, for z <= 1, for x >= L and for z >= L. So such a cap is <= 0 only for 10 <= x < L and 1 < z < L, and an integer z is then at least 2.
arith_window. These caps are positive for all z >= b_0 - H, so in the window.
S0 and S1. The table of the caps of the arithmetic says that in the hole of one cap all others are positive, and that the holes of two different caps are in rows with a distance of at least 2.
lk_val. Expand the squares in the definition of the linking cap.
points. A linear form that is >= 0 at all vectors of the list and is not 0 is a positive multiple of the value at a point (p, q, t). At this point all sides, all cube forms and all caps are >= 0. The cube forms say 0 <= t_l <= 1.

=== STATEMENTS
* Ok.arith_cells : A cap of the arithmetic is <= 0 only at cells with 10 <= x < L and 2 <= z < L.
* Ok.S0 : In the hole of one cap of the arithmetic all other caps of the arithmetic are positive.
* Ok.S1 : Two cells in the holes of two different caps of the arithmetic are in rows whose distance is at least 2.
* Ok.points : For sizes of at least L, a linear form that is not 0 and is >= 0 at all vectors of the list of the host is a positive multiple of the value at a point at which all sides, all cube forms and all caps are >= 0 and whose last coordinates are between 0 and 1.
* lk_val : The value of a linking cap with the centre m at a point is (x - m)^2 + (z - b_0)^2 - 4 + 3 t_j, with X in the place of x^2 and Z in the place of z^2.
-/

/-! # Nameless spaces: host recall

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

namespace PT4.Fdm.W.Big.Shape

open PT4.Dm PT4.Dm.W PT4.Fdm PT4.Fdm.W PT4.Fdm.W.Big

open PT4.Dim (F5 FF Ix Base)

open PT4.Arith (pt Ell)

open PT4.Per (cv XF In)

open PT4.Cls (PG Grid)

variable {r : ℕ} {S KU : Type} {D : Shape r S KU}

/-- where a cap of the arithmetic is ≤ 0 we have 10 ≤ x < L and 1 < z < L -/
theorem Ok.arith_low (O : D.Ok) (y : S) (i : D.ι) {x z : ℝ} (h : (D.C y i).F x z ≤ 0) : 10 ≤ x ∧ x < D.L ∧ 1 < z ∧ z < D.L := by
  have a := (O.core D.L D.L le_rfl le_rfl).sys y
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra k
  · exact absurd (O.edge y i x z (Or.inl (not_le.1 k))) (not_lt.2 h)
  · exact absurd (a.I1 i x z (Or.inl (not_lt.1 k))) (not_lt.2 h)
  · exact absurd (O.edge y i x z (Or.inr (not_lt.1 k))) (not_lt.2 h)
  · exact absurd (a.I1 i x z (Or.inr (not_lt.1 k))) (not_lt.2 h)

/-- the cells at which a cap of the arithmetic is ≤ 0: 10 ≤ x < L and 2 ≤ z < L -/
theorem Ok.arith_cells (O : D.Ok) (y : S) (i : D.ι) (τ : ℕ ⊕ D.Λ) (z : ℕ) (h : (D.C y i).F (cv (D.ξ y) τ) z ≤ 0) : 10 ≤ cv (D.ξ y) τ ∧ cv (D.ξ y) τ < D.L ∧ 2 ≤ z ∧ z < D.L := by
  obtain ⟨a, b, c, d⟩ := O.arith_low y i h
  exact ⟨a, b, by exact_mod_cast c, by exact_mod_cast d⟩

/-- the caps of the arithmetic are positive over the window -/
theorem Ok.arith_window (O : D.Ok) (y : S) (i : D.ι) (x z : ℝ) (h : |z - D.b0| ≤ D.H) : 0 < (D.C y i).F x z := O.win y i x z (by linarith [(abs_le.1 h).1])

/-- (S0) for the caps of the arithmetic: in the hole of one all others are positive -/
theorem Ok.S0 (O : D.Ok) (y : S) {i j : D.ι} (ij : i ≠ j) (τ : ℕ ⊕ D.Λ) (z : ℕ) (h : (D.C y i).F (cv (D.ξ y) τ) z < 0) : 0 < (D.C y j).F (cv (D.ξ y) τ) z := by
  have K := O.core D.L D.L le_rfl le_rfl
  obtain ⟨a, b, c, d⟩ := O.arith_cells y i τ z h.le
  refine (K.sys y).I2 i j ij _ ?_ z d.le h
  rcases τ with m | a'
  · have b : (m : ℝ) < D.L := b
    exact Or.inr ⟨m, by exact_mod_cast b.le, rfl⟩
  · exact Or.inl (PT4.Per.mem_XF.2 ⟨a', rfl⟩)

/-- (S1) for the caps of the arithmetic, in a stronger form: cells in the holes of two different caps lie in rows with distance at least 2 -/
theorem Ok.S1 (O : D.Ok) (y : S) {i j : D.ι} (ij : i ≠ j) (τ τ' : ℕ ⊕ D.Λ) (z z' : ℕ) (h : (D.C y i).F (cv (D.ξ y) τ) z < 0) (h' : (D.C y j).F (cv (D.ξ y) τ') z' < 0) : z + 1 < z' ∨ z' + 1 < z := by
  by_contra k
  exact ij ((O.core D.L D.L le_rfl le_rfl).sep y i j τ τ' z z' h h' (by omega) (by omega))

/-- the value of a linking cap: (x - m)² + (z - b₀)² - 4 + 3 s_j, with X in place of x² and Z in place of z² -/
theorem lk_val (m b0 : ℝ) (j : Fin r) (p q : ℝ × ℝ) (τ : Fin r → ℝ) : pnt p q τ (lkP m b0 j) = (p.2 - 2 * m * p.1 + m ^ 2) + (q.2 - 2 * b0 * q.1 + b0 ^ 2) - 4 + 3 * τ j := by
  rw [pnt_all]
  have : ∑ i, τ i * (lkP m b0 j).2 i = 3 * τ j := by
    show ∑ i, τ i * ((3 : ℝ) • (Pi.single j 1 : Fin r → ℝ)) i = _
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) fun h => absurd (Finset.mem_univ j) h]
    simp; ring
  rw [this]; simp [lkP]; ring

/-- THE FACETS ARE POINTS OF Q: a form ψ ≠ 0 that is ≥ 0 on all vectors of the list is a positive multiple of the value at a point (p, q, τ), and there all sides, cube forms and caps are ≥ 0: the point is in Q -/
theorem Ok.points (O : D.Ok) (y : S) {N1 M1 : ℕ} (h1 : D.L ≤ N1) (h2 : D.L ≤ M1) {ψ : Dual ℝ (FF r)} (h0 : ψ ≠ 0) (h : ∀ i, 0 ≤ ψ (D.lst N1 M1 y i)) :
    ∃ (c : ℝ) (p q : ℝ × ℝ) (τ : Fin r → ℝ), 0 < c ∧ ψ = c • pnt p q τ ∧ (∀ i, 0 ≤ pnt p q τ (D.lst N1 M1 y i)) ∧ ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 := by
  have G := (O.core N1 M1 h1 h2).grid y
  have : NeZero (D.n N1) := ⟨by unfold Shape.n; omega⟩
  have : NeZero (PT4.Arith.mm M1) := ⟨by unfold PT4.Arith.mm; omega⟩
  obtain ⟨c, p, q, τ, c0, e⟩ := nf G h0 h
  have nn : ∀ i, 0 ≤ pnt p q τ (D.lst N1 M1 y i) := fun i => by
    have := h i
    rw [e, LinearMap.smul_apply, smul_eq_mul] at this
    exact nonneg_of_mul_nonneg_right this c0
  refine ⟨c, p, q, τ, c0, e, nn, fun l => ⟨?_, ?_⟩⟩
  · have := nn (.p l)
    rwa [show pnt p q τ (D.lst N1 M1 y (.p l)) = τ l from pnt_e _ _ _ _] at this
  · have := nn (.q l)
    rw [show pnt p q τ (D.lst N1 M1 y (.q l)) = 1 - τ l from pnt_q _ _ _ _] at this
    linarith

end PT4.Fdm.W.Big.Shape
