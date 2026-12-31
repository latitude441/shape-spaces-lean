/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.HostRank
public import Library.FacetEveryDimension.Lock

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

ONE MEMBER IN THE HOST, end: (C1), (C2), the order of recovery, no two vectors proportional, and `HPoly` of the whole list.
`Mb`: a member with the strict conditions in a base that contains its window. X = the whole list, T_j = the pin j.
(C1) at a cell of ok a column or a row is outside of [-hh, hh], so `place` gives L > 0. (C2) `link_known` with the cells of the circles of radius 2 and 1; the two centres of one segment are different. T_j >= 0 on X (`pin_tab`, `pos_of`); it is 0 at the two sides at the column u j and at the caps of j; these determine it (`pin_det'`).
`det`: each vector of X is known, up to a factor, from the forms >= 0 on X that are 0 at it. `np`: no two are proportional. So for i /= j some form >= 0 on X is 0 at i and > 0 at j; the sum over j is 0 at i only. This gives `HPoly`. `kn`: the order of recovery: cells; caps and linking caps from cells; pins from two sides and the caps; facet vectors from their pins. A pin has a zero at a side, so its zero set does not consist of facet vectors only.

Notes on the statements. No cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Facet every dimension: known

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

section

variable {r nb : ℕ} {J C : Type} {d : Pd r J} {A : Dat r J nb} {W Δ B : ℕ} {q : J → C} {G : C → FF r} {n m a0 c0 : ℕ} {κ : Type} {f g : ℕ → ℝ} {E : κ → Ell} {ok : ZMod n → ZMod m → Prop}

theorem hgt_dg (j : J) : dg d q G j + (d.v j : ℝ) ^ 2 = d.hgt j (G (q j)) := by unfold dg; ring

theorem side_sd {t : ZMod n} (h : t.val + 1 < n) (L : Kp r J ⊕ C → FF r) : (gbase n m f g E ok).vec L (.v t) = sd r (f t.val) (f (t.val + 1)) := by
  refine Prod.ext ?_ rfl
  funext i
  show (PT4.Cls.gvec n m f g E (.inl t)) i = _
  fin_cases i <;> simp [PT4.Cls.gvec, side, h, sd]

theorem sd_comm (a b : ℝ) : sd r a b = sd r b a := by unfold sd; rw [mul_comm, add_comm]

end

end PT4.Dm.W
