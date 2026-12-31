/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Classes.Nl
public import Library.RestrictNoNames.Plane

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

A LINEAR MAP THAT PERMUTES THE VERTEX RAYS OF TWO POLYTOPES ON THE HOST, for ANY caps. Let Phi be an injective linear map of R^5 that carries each vertex vector of the system (X, C) to a positive multiple of a vertex vector of (X', C'), one to one. If N1 is large against the number of rows, of caps and of further columns, then on the column sides Phi is a factor times the identity and X = X', or X' contains L - x for each x in X (L = N1 + 100).
(A) `cols`: columns go to columns, by counting. (B) `third`: the coordinate 2 of Phi is 0 on the forms of degree <= 1 in the column variable, by the caps cD(3j) of one height. (C) So Phi is on the column sides a constant times an affine map of (product, sum), and `plane3` gives the two cases with the numbers of the map.

Notes on the statements. `gv` = the vertex vectors of a system on the common vertex set. No polytope is needed for this statement.

=== STATEMENTS
* Wk, bad : Two systems on the same host (width N1, rows up to M1 + 100, c further columns) are given, each with its set X of further columns, numbers in (0, N1) that are no integers, and with any finite list of caps with mu > 0 (`Wk`); nothing else is asked of the caps. Suppose that N1 >= 3 (9 (M1 + 101) + number of caps + 5 (4 c + 2) + 3) + 1000. If an injective linear map Phi of R^5 carries each vertex vector of the first system to a positive multiple of a vertex vector of the second one, one to one, then there is k not 0 such that Phi maps the first three coordinates to themselves with (0,0,1) going to a vector with third coordinate k, and either X = X' and Phi is k times the identity on the first three coordinates, or N1 + 100 - x is in X' for each x in X. The steps: columns go to columns (`cols`); few vertices are not standard column caps (`bad`); the third coordinate of Phi vanishes on (1,0,0) and (0,1,0) (`third`).
-/

/-! # Restrict no names: same

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.Red PT4.Arith PT4.Nls

open PT4.Cls (VV Qc gv)

namespace PT4.Ng

section

variable {ι : Type} {N1 M1 c : ℕ} {X X' : Finset ℝ} {C C' : ι → Ell}

/-- all that is asked of a system: the further columns are numbers in (0, N1) that are not integers, and the caps are not flat in the rows -/
structure Wk (N1 : ℕ) (X : Finset ℝ) (C : ι → Ell) : Prop where
  hX : ∀ x ∈ X, 0 < x ∧ x < N1 ∧ ∀ k : ℤ, x ≠ k
  mu : ∀ i, 0 < (C i).mu

theorem gv4_ne (hA : Wk N1 X C) (y : YY ι N1 M1 c) : gv N1 M1 c X C (.inr y) 4 ≠ 0 := by
  rcases y with r | i | d
  · show side (mm M1) (fun k => (k : ℝ)) r.val 2 ≠ 0
    unfold side; split_ifs <;> simp
  · exact (hA.mu i).ne'
  · rw [gv4]; exact (mu_pos1 _).ne'

theorem colu_c (hA : Wk N1 X C) (h : X.card = c) : Colu (N1 + c + 100 + 1) ((N1 : ℝ) + 100) X (col N1 X) := by
  subst h; exact colu hA.hX

variable {σ : VV ι N1 M1 c ≃ VV ι N1 M1 c} {Φ : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)} {l : VV ι N1 M1 c → ℝ}

open Classical in
/-- few codes belong to vertices that are not standard column caps -/
theorem bad [Fintype ι] (hA : Wk N1 X C) (h : X.card = c) (S : Finset ℕ) (y : ℕ → YY ι N1 M1 c) (hy : Set.InjOn y S) (hb : ∀ j ∈ S, ¬ Gd N1 M1 c X (y j)) :
    S.card ≤ 9 * (M1 + 101) + Fintype.card ι + 5 * (4 * c + 2) := by
  have cu := colu_c hA h
  let n := N1 + c + 100 + 1
  let Z := ((Finset.range n).filter fun t => ¬ Cl n (col N1 X) t) ∪ (((Finset.range n).filter fun t => ¬ Cl n (col N1 X) t).image fun t => t + 1)
  have cZ : Z.card ≤ 4 * c + 2 := by
    have a := Finset.card_union_le ((Finset.range n).filter fun t => ¬ Cl n (col N1 X) t) (((Finset.range n).filter fun t => ¬ Cl n (col N1 X) t).image fun t => t + 1)
    have b := Finset.card_image_le (s := (Finset.range n).filter fun t => ¬ Cl n (col N1 X) t) (f := fun t => t + 1)
    have d := ncl cu
    rw [h] at d
    change ((Finset.range n).filter fun t => ¬ Cl n (col N1 X) t).card ≤ _ at d
    show (_ ∪ _ : Finset ℕ).card ≤ _
    omega
  let T : Finset (RR ι M1 ⊕ (Fin 5 × ℕ)) := (Finset.univ : Finset (RR ι M1)).disjSum ((Finset.univ : Finset (Fin 5)) ×ˢ Z)
  have cT : T.card ≤ 9 * (M1 + 101) + Fintype.card ι + 5 * (4 * c + 2) := by
    simp only [T, Finset.card_disjSum, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [card_RR]; omega
  refine (Finset.card_le_card_of_injOn (t := T) (fun j => cod (y j)) (fun j hj => ?_) (fun a ha b hb' e => hy ha hb' (cod_inj e))).trans cT
  show cod (y j) ∈ T
  rcases k : cod (y j) with r | p
  · exact Finset.mem_disjSum.2 (Or.inl ⟨r, Finset.mem_univ _, rfl⟩)
  · refine Finset.mem_disjSum.2 (Or.inr ⟨p, Finset.mem_product.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
    obtain ⟨d, e1, e2⟩ := cod_inr k
    have ns : ¬ Std N1 X d.1 := fun q => hb j hj ⟨d, p, e1, e2, q⟩
    obtain ⟨d, od⟩ := d
    rcases d with ⟨z, s⟩ | j | j | ⟨t, s⟩ | i | i | _ | _ | _ <;> simp only [kd, Option.some.injEq, reduceCtorEq] at e2 <;> subst e2 <;> simp only [Std, not_true_eq_false] at ns
    simp only [Ix0.Ok] at od
    show t ∈ Z
    by_contra q
    simp only [Z, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image, not_or, not_and, not_not, not_exists] at q
    have q1 := q.1 (by omega)
    have q2 : Cl n (col N1 X) (t - 1) := by
      by_contra w
      exact q.2 (t - 1) ⟨by omega, w⟩ (by omega)
    have q3 := q2.2
    rw [Nat.sub_add_cancel od.1] at q3
    exact ns ⟨q3, q1.2⟩

end

end PT4.Ng
