/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.RoadDefs
public import Library.TwoFacetsJoint.SlabPassage
public import Library.FacetsJointCompact.CaseTwo

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
For lists g_j in the hyperplanes l_j = 0 (`PosM`) with corners: `mM_li`: the four vectors of `mM j` are independent.

The chart of `Start`.
Sigma = sum l_j is 1 at p^ and 0 on mM j0, so sigma is the first coordinate. l_j(p^) > 0, because l_j is 0 at c_j and > 0 at the other centres. A relation of mM j: apply l_j, so the first coefficient is 0; the rest is a relation of the four vectors of the corner. In the coordinates l_j is a_j (1, -phi_j) with a_j = l_j(p^). l_j = 0 on D_j gives phi_j = 1 on D_j; l_i > 0 on D_j gives phi_i < 1. sum l_j = sigma gives sum a_j = 1, sum a_j phi_j = 0. The mean of the c_j is p^, so sum c_j = 0. The way back: the inverse coordinate map, and the factors sigma(g_jv) at the marked vertices.

Notes on the statements. The definitions with no change. No cited theorem.

=== STATEMENTS
* mM_li : The chart of `Start`. For lists g_j in the hyperplanes l_j = 0 (`PosM`) with corners: `mM_li`: the four vectors of `mM j` are independent.
-/

/-! # Facets joint compact: start chart

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Jq

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp unitInterval

section pt

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {l : J → EV 5} {g : ∀ j, V j → EV 5}

variable (P : PosM g l) (J2 : 2 ≤ Fintype.card J)

include J2 in
theorem oth (j : J) : ∃ i, i ≠ j := Fintype.exists_ne_of_one_lt_card (by omega) j

include P in
theorem ln (j i : J) (v : V i) : 0 ≤ l j ⬝ᵥ g i v := by
  classical
  by_cases q : j = i
  · subst q; exact (P.z j v).ge
  · exact (P.p j i q v).le

include P J2 in
theorem sg0 (j : J) (v : V j) : 0 < sgm l ⬝ᵥ g j v := by
  unfold sgm; rw [sum_dotProduct]
  obtain ⟨i, hi⟩ := oth J2 j
  exact Finset.sum_pos' (fun i _ => ln P i j v) ⟨i, Finset.mem_univ _, P.p i j hi v⟩

include P J2 in
theorem sg_nr (j : J) (v : V j) : sgm l ⬝ᵥ nr (sgm l) (g j) v = 1 := by
  unfold nr; rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ (sg0 P J2 j v).ne']

include P J2 in
theorem ln_nr (i j : J) (ij : i ≠ j) (v : V j) : 0 < l i ⬝ᵥ nr (sgm l) (g j) v := by
  unfold nr; rw [dotProduct_smul, smul_eq_mul]; exact mul_pos (inv_pos.2 (sg0 P J2 j v)) (P.p i j ij v)

include P in
theorem lz_nr (j : J) (v : V j) : l j ⬝ᵥ nr (sgm l) (g j) v = 0 := by
  unfold nr; rw [dotProduct_smul, P.z, smul_zero]

variable [nV : ∀ j, Nonempty (V j)]

theorem ctr_dot (q : EV 5) (j : J) : q ⬝ᵥ ctr l g j = (Fintype.card (V j) : ℝ)⁻¹ * ∑ v, q ⬝ᵥ nr (sgm l) (g j) v := by
  unfold ctr; rw [dotProduct_smul, smul_eq_mul, dotProduct_sum]

theorem pM_dot (q : EV 5) : q ⬝ᵥ pM l g = (Fintype.card J : ℝ)⁻¹ * ∑ j, q ⬝ᵥ ctr l g j := by
  unfold pM; rw [dotProduct_smul, smul_eq_mul, dotProduct_sum]

include P J2 in
theorem sg_ctr (j : J) : sgm l ⬝ᵥ ctr l g j = 1 := by
  rw [ctr_dot]; simp only [sg_nr P J2]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; exact inv_mul_cancel₀ (by have := Fintype.card_pos (α := V j); positivity)

include P J2 in
theorem sg_pM : sgm l ⬝ᵥ pM l g = 1 := by
  rw [pM_dot]; simp only [sg_ctr P J2]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; exact inv_mul_cancel₀ (by have : 0 < Fintype.card J := by omega
                                                                                            positivity)

include P in
theorem lz_ctr (j : J) : l j ⬝ᵥ ctr l g j = 0 := by rw [ctr_dot]; simp only [lz_nr P]; simp

include P J2 in
theorem ln_ctr (i j : J) (ij : i ≠ j) : 0 < l i ⬝ᵥ ctr l g j := by
  rw [ctr_dot]
  exact mul_pos (by have := Fintype.card_pos (α := V j); positivity) (Finset.sum_pos (fun v _ => ln_nr P J2 i j ij v) Finset.univ_nonempty)

include P J2 in
theorem a_pos (j : J) : 0 < l j ⬝ᵥ pM l g := by
  classical
  rw [pM_dot]
  obtain ⟨i, hi⟩ := oth J2 j
  refine mul_pos (by have : 0 < Fintype.card J := by omega
                     positivity) (Finset.sum_pos' (fun i _ => ?_) ⟨i, Finset.mem_univ _, ln_ctr P J2 j i hi.symm⟩)
  by_cases q : j = i
  · subst q; exact (lz_ctr P j).ge
  · exact (ln_ctr P J2 j i q).le

variable {a b c d : ∀ j, V j}

include P J2 in
theorem sg_mM (j : J) (n : Fin 4) : sgm l ⬝ᵥ mM l g a b c d j n = 0 := by
  refine Fin.cases ?_ (fun k => ?_) n
  · show _ ⬝ᵥ (ctr l g j - pM l g) = 0
    rw [dotProduct_sub, sg_ctr P J2, sg_pM P J2, sub_self]
  · show _ ⬝ᵥ Jl.frm (sgm l) (g j) (a j) (b j) (c j) (d j) k = 0
    fin_cases k <;> simp only [Jl.frm] <;> exact (dotProduct_sub _ _ _).trans (by rw [sg_nr P J2, sg_nr P J2, sub_self])

include P in
theorem lz_frm (j : J) (k : Fin 3) : l j ⬝ᵥ Jl.frm (sgm l) (g j) (a j) (b j) (c j) (d j) k = 0 := by
  fin_cases k <;> simp only [Jl.frm] <;> exact (dotProduct_sub _ _ _).trans (by rw [lz_nr P, lz_nr P, sub_self])

include P J2 in
/-- the frame of a corner, with the direction of the centre, is a basis of sigma = 0 -/
theorem mM_li (H : ∀ j, Fac3 (L j) (g j)) (j : J) {A B : Ft (L j)} (C : Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c j) (d j) A B) : LinearIndependent ℝ (mM l g a b c d j) := by
  classical
  obtain ⟨i, ij⟩ := oth J2 j
  obtain ⟨u⟩ := nV i
  have hp : ∀ v, 0 < (sgm l - l j) ⬝ᵥ g j v := fun v => by rw [sub_dotProduct, P.z, sub_zero]; exact sg0 P J2 j v
  have s0 := P.p j i ij.symm u
  have t0 := hp (a j)
  set s := l j ⬝ᵥ g i u with hs
  set r := (sgm l - l j) ⬝ᵥ g i u with hr
  set t := (sgm l - l j) ⬝ᵥ g j (a j) with ht
  have F := crn_li (H j) (l1 := sgm l - l j) (l2 := l j) (p := s⁻¹ • g i u - ((1 + s⁻¹ * r) / t) • g j (a j)) hp (P.z j)
    (by rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, ← hr, ← ht, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ t0.ne']; ring)
    (by rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, P.z, ← hs, smul_zero, sub_zero, smul_eq_mul, inv_mul_cancel₀ s0.ne']) C
  rw [Fintype.linearIndependent_iff] at F ⊢
  intro x hx
  have e : x 0 • (ctr l g j - pM l g) + ∑ k : Fin 3, x k.succ • Jl.frm (sgm l) (g j) (a j) (b j) (c j) (d j) k = 0 := by rw [← hx, Fin.sum_univ_succ]; rfl
  have x0 : x 0 = 0 := by
    have := congrArg (l j ⬝ᵥ ·) e
    simp only [dotProduct_add, dotProduct_smul, dotProduct_sum, lz_frm P, dotProduct_sub, lz_ctr P, mul_zero, Finset.sum_const_zero, dotProduct_zero, smul_eq_mul] at this
    have q := a_pos P J2 (g := g) j
    rcases mul_eq_zero.1 (show x 0 * (l j ⬝ᵥ pM l g) = 0 by linear_combination -this) with h | h
    · exact h
    · exact absurd h q.ne'
  rw [x0, zero_smul, zero_add] at e
  have κ : ∀ v, (sgm l ⬝ᵥ g j v)⁻¹ ≠ 0 := fun v => inv_ne_zero (sg0 P J2 j v).ne'
  have := F ![-(x 1 + x 2 + x 3) * (sgm l ⬝ᵥ g j (a j))⁻¹, x 1 * (sgm l ⬝ᵥ g j (b j))⁻¹, x 2 * (sgm l ⬝ᵥ g j (c j))⁻¹, x 3 * (sgm l ⬝ᵥ g j (d j))⁻¹] (by
    rw [← e]; funext m
    simp [Fin.sum_univ_four, Fin.sum_univ_three, Jl.frm, nr, show (2 : Fin 3).succ = 3 from rfl, show (1 : Fin 3).succ = 2 from rfl]; ring)
  have y1 := this 1; have y2 := this 2; have y3 := this 3
  simp only [Matrix.cons_val] at y1 y2 y3
  intro n; fin_cases n
  · exact x0
  · exact (mul_eq_zero.1 y1).resolve_right (κ _)
  · exact (mul_eq_zero.1 y2).resolve_right (κ _)
  · exact (mul_eq_zero.1 y3).resolve_right (κ _)

theorem bal_ctr (J2 : 2 ≤ Fintype.card J) : ∑ j, (ctr l g j - pM l g) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, pM, smul_smul, mul_inv_cancel₀, one_smul, sub_self]
  have : 0 < Fintype.card J := by omega
  positivity

end pt

section cd

variable {p : EV 5} {U : Fin 4 → EV 5} (hB : (Bm p U).det ≠ 0)

include hB

/-- a form in the coordinates -/
theorem co_dot (q z : EV 5) : q ⬝ᵥ z = (q ⬝ᵥ p) * co p U z 0 + (fun i => q ⬝ᵥ U i) ⬝ᵥ tl p U z := by
  conv_lhs => rw [co_exp hB z]
  simp only [dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  rw [mul_comm]; congr 1; rw [dotProduct]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem tl_p : tl p U p = 0 := by
  have := co_bm hB (up 1 0)
  have e : up 1 (0 : EV 4) ᵥ* Bm p U = p := by rw [Bm_mul]; simp [Jl.up]
  rw [e] at this; show Fin.tail (co p U p) = 0; rw [this]; rfl

theorem tl_U (n : Fin 4) : tl p U (U n) = Pi.single n 1 := by
  have := co_bm hB (up 0 (Pi.single n 1))
  have e : up 0 (Pi.single n 1 : EV 4) ᵥ* Bm p U = U n := by rw [Bm_mul]; simp [Jl.up, Pi.single_apply]
  rw [e] at this; show Fin.tail (co p U (U n)) = _; rw [this]; rfl

end cd

end PT4.Jq
