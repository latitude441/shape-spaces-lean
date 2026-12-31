/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Rim
public import Library.FacetEveryDimension.Link

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

ONE MEMBER IN THE HOST: the base of part 7 with the caps, the linking caps and the facet vectors of one member. (C1), (C2), the order of recovery `KnS` with pins, and `HPoly` of the whole list.
WORDS. `BH`: the columns and rows of the window sit in those of the base (`Emb`), the base is good, and no cell of ok is in the window. X = the list of the base with L = `wL`.
(1) A point that is in the window polygons and under the chords -hh, hh is >= 0 on all sides and > 0 on all caps of the base (`Emb.sides`, `Emb.pos`); so a form is >= 0 on X as soon as it is >= 0 on L (`pos_of`). (2) A vector of L is <= 0 only under the chords (`place`), so it is > 0 at the cells of ok: (C1).
At the cells of a linking cap the column is > W. So these cells are valid. (4) So caps and linking caps are known from cells, then the pins from two sides and r + 2 caps, then each facet vector from its pins.
(5) `HPoly`: for i /= j there is a form of the list >= 0 that is 0 at i and > 0 at j, else j would be a multiple of i; the sum of these forms over j.

Notes on the statements. For each member with the strict conditions. No cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Facet every dimension: host rank

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Dm.W

open PT4.Dm

open PT4.Dim (F5 FF Ix Base)

open PT4.Dim.K (GoodK)

open PT4.Dim.Lay (slp lnk slp_sum cellF cellF_apply circ sq circ_ind link_known)

open PT4.Cls (Inc1 sv sv_reg sv_cl PG sv_pt pg_pt Grid)

open PT4.Arith (pt side Ell)

open PT4.Fb (Emb)

open PT4.Red (T)

section

variable {r nb : ℕ} {J C : Type} {d : Pd r J} {A : Dat r J nb} {W Δ B : ℕ} {q : J → C}

/-! ## 1. Facet vectors far away -/
theorem bd_far1 {W : ℝ} {w : FF r} (h : Bd W w) (hW : 1 ≤ W) {p q : ℝ × ℝ} {τ : Fin r → ℝ} (hp : p.1 ^ 2 ≤ p.2) (hq : q.1 ^ 2 ≤ q.2) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1) (k : W ^ 2 ≤ p.2) (k' : q.2 ≤ p.2) :
    0 < pnt p q τ w := by
  obtain ⟨h1, h2, h3, -⟩ := h
  have X0 : 0 ≤ p.2 := le_trans (sq_nonneg _) hp
  obtain ⟨s, hs⟩ : ∃ s, s = √p.2 := ⟨_, rfl⟩
  have s2 : s ^ 2 = p.2 := by rw [hs]; exact Real.sq_sqrt X0
  have s0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have sW : W ≤ s := by rw [hs]; exact Real.le_sqrt_of_sq_le k
  have x1 : -s ≤ p.1 ∧ p.1 ≤ s := abs_le.1 (abs_le_of_sq_le_sq (hp.trans s2.ge) s0)
  have z1 : -s ≤ q.1 ∧ q.1 ≤ s := abs_le.1 (abs_le_of_sq_le_sq ((hq.trans k').trans s2.ge) s0)
  have m : ∀ {a t : ℝ}, -s ≤ t → t ≤ s → -(s * |a|) ≤ t * a := fun {a t} ha hb => by
    have : |t * a| ≤ s * |a| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨ha, hb⟩) (abs_nonneg _)
    exact (abs_le.1 this).1
  have m0 := m (a := w.1 0) (t := 1) (by linarith) (by linarith)
  have m1 := m (a := w.1 1) x1.1 x1.2
  have m3 := m (a := w.1 3) z1.1 z1.2
  have ms : -(s * ∑ l, |w.2 l|) ≤ ∑ l, τ l * w.2 l := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun l _ => m (by linarith [(hτ l).1]) (by linarith [(hτ l).2])
  have Z0 : 0 ≤ q.2 * w.1 4 := mul_nonneg ((sq_nonneg _).trans hq) h2.le
  have c1 := mul_lt_mul_of_pos_left h3 (show 0 < s by linarith)
  have c2 : s * (W * w.1 2) ≤ p.2 * w.1 2 := by
    rw [← s2, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith) h1.le
  rw [pnt_all]
  linarith

theorem bd_sw {W : ℝ} {w : FF r} (h : Bd W w) (p q : ℝ × ℝ) (τ : Fin r → ℝ) : ∃ w' : FF r, Bd W w' ∧ pnt q p τ w' = pnt p q τ w := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨(![w.1 0, w.1 3, w.1 4, w.1 1, w.1 2], w.2), ⟨h2, h1, ?_, ?_⟩, ?_⟩
  · show |w.1 0| + |w.1 3| + |w.1 1| + _ < W * w.1 4; linarith
  · show |w.1 0| + |w.1 3| + |w.1 1| + _ < W * w.1 2; linarith
  · rw [pnt_all, pnt_all]; simp; ring

theorem bd_far {W : ℝ} {w : FF r} (h : Bd W w) (hW : 1 ≤ W) {p q : ℝ × ℝ} {τ : Fin r → ℝ} (hp : p.1 ^ 2 ≤ p.2) (hq : q.1 ^ 2 ≤ q.2) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1) (k : W ^ 2 ≤ p.2 ∨ W ^ 2 ≤ q.2) :
    0 < pnt p q τ w := by
  rcases le_total q.2 p.2 with l | l
  · exact bd_far1 h hW hp hq hτ (k.elim id fun k => k.trans l) l
  · obtain ⟨w', h', e⟩ := bd_sw h p q τ
    rw [← e]; exact bd_far1 h' hW hq hp hτ (k.elim (fun k => k.trans l) id) l

variable {D : J → ℝ} {G : C → FF r}

theorem sq_pts (m R : ℝ) (hR : 0 ≤ R) (i : Fin 4) : ((sq m 0 R i).1 - m) ^ 2 + (sq m 0 R i).2 ^ 2 = R ^ 2 ∧ m - R ≤ (sq m 0 R i).1 ∧ (sq m 0 R i).1 ≤ m + R := by
  fin_cases i <;> refine ⟨?_, ?_, ?_⟩ <;> simp [PT4.Dim.Lay.sq] <;> linarith

variable {n m a0 c0 : ℕ} {κ : Type} {f g : ℕ → ℝ} {E : κ → Ell} {ok : ZMod n → ZMod m → Prop}

theorem cl_q {p : ℝ × ℝ} (h : p.2 < (A.hh : ℝ) ^ 2) : 0 < sv (2 * A.hh + 1) (gw A) (2 * A.hh + 1 - 1) p := by
  have e1 : gw A (2 * A.hh + 1 - 1) = A.hh := by unfold gw; rw [Nat.add_sub_cancel]; push_cast; ring
  have e0 : gw A 0 = -A.hh := by unfold gw; simp
  rw [sv_cl (by omega), e0, e1]; nlinarith

/-! ## 4. Cells -/
noncomputable def ind {r : ℕ} (S : Finset (Fin r)) : Fin r → ℝ := fun j => by classical exact if j ∈ S then 1 else 0

theorem ind_box (S : Finset (Fin r)) : ∀ l, 0 ≤ ind S l ∧ ind S l ≤ 1 := fun l => by unfold ind; split_ifs <;> norm_num

theorem ind_mem {S : Finset (Fin r)} {l : Fin r} (h : l ∈ S) : ind S l = 1 := by unfold ind; rw [ite_eq_left h]

theorem ind_not {S : Finset (Fin r)} {l : Fin r} (h : l ∉ S) : ind S l = 0 := by unfold ind; rw [ite_eq_right h]

theorem ind_e : ind (∅ : Finset (Fin r)) = t0 r := funext fun l => ind_not (by simp)

theorem ind_1 (l : Fin r) : ind ({l} : Finset (Fin r)) = t1 l := funext fun l' => by
  by_cases h : l' = l
  · subst h; rw [ind_mem (by simp)]; simp [t1]
  · rw [ind_not (by simpa using h)]; simp [t1, h]

theorem A_cell (x z : ℝ) : PT4.Arith.TL (pt x) (pt z) = cellF x z := LinearMap.ext fun e => by
  rw [cellF_apply]; show T (pt x) (pt z) e = _; simp only [T, pt]

theorem TL_ind (x z : ℝ) (S : Finset (Fin r)) : PT4.Dim.TL (cellF x z) S = pnt (x, x ^ 2) (z, z ^ 2) (ind S) := LinearMap.ext fun w => by
  rw [PT4.Dim.TL_apply, pnt_ce]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ h => by rw [ind_not h, zero_mul]]
  exact Finset.sum_congr rfl fun j h => by rw [ind_mem h, one_mul]

theorem row_int {A : Dat r J nb} {w : ℤ} (h : |w| ≤ A.hh) : ∃ c, c < 2 * A.hh + 1 ∧ gw A c = w := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  refine ⟨(w + A.hh).toNat, by omega, ?_⟩
  have : (((w + A.hh).toNat : ℕ) : ℤ) = w + A.hh := Int.toNat_of_nonneg (by omega)
  have : (((w + A.hh).toNat : ℕ) : ℝ) = w + A.hh := by exact_mod_cast this
  unfold gw; rw [this]; ring

theorem sq_lt_of {x h : ℝ} (h1 : -h < x) (h2 : x < h) : x ^ 2 < h ^ 2 := sq_lt_sq' h1 h2

end

end PT4.Dm.W
