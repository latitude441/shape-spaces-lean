/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyEveryType.Core
public import Library.FacetFamilyEveryType.Inwin
public import Library.FacetFamilyEveryType.Framered
public import Library.FacetEveryType.Windense

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

The hosts for a family of stars in the window frame over any basic set.
As for a finite list; the step `list_set` (a finite list of algebraic columns is a basic set) is not used. The columns of the rational window are regular on S: Z, a, b are quotients with the denominators 7 +- z, Al(a) = (27 + 5 a)/42 on the range of a, and er(a) = 3 - Be(a)/Al(a). So `family_hostF` applies to S itself. (N) The host has more than N1 >= N column names. (fields, up) y over L: the core is over L by `gv_up`; the caps of the window and the vectors W are regular in y; the change of the window is rational. (fields, down) `gv_down` and the field clause of `family_hostF`.

Notes on the statements. S may be infinite, not bounded, not closed. The hidden facets are all other facets. No cited theorem, no table.

=== STATEMENTS
* th_L : The change of the window is over L
* col_reg : The columns of the window are regular
* cap_reg : The caps of the window are regular
-/

/-! # Facet family every type: host

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module Matrix PT4.Arith PT4.Per PT4.Ari

open PT4.Cls (VV gv gvec Inc1 PG sv sv_pt T_A T_B T_C)

open PT4.Fp (Reg)

namespace PT4.Fm

open PT4.Fv (E5 Pol)

open PT4.Pa

open PT4.Fk (dv dv_dot vd vd_apply)

open PT4.Fa (RQ rq_rat reg_rq Reg.one Reg.zero)

open PT4.Fb hiding Dc ofs cx cl Ex Dp_T Dm_T cl_in cl_cases cl_le ofs_mono vp

open PT4.Pb hiding Pn4

theorem isRat_iff {x : ℝ} : IsRat x ↔ x ∈ RQ := ⟨fun ⟨r, h⟩ => h ▸ rq_rat r, fun ⟨r, h⟩ => ⟨r, h.symm⟩⟩

/-- the change of the window is over L -/
theorem th_L {L : Subfield ℝ} {α d δ : ℝ} (α0 : 0 < α) (h1 : α ∈ L) (h2 : d ∈ L) (h3 : δ ∈ L) {v : E5} (hv : ∀ a, v a ∈ L) (a : Fin 5) : th d δ α0 v a ∈ L := by
  have n2 : (2 : ℝ) ∈ L := ofNat_mem L 2
  have q := pow_mem h1 2
  have e1 : v 1 / α - 2 * d * v 2 / α ^ 2 ∈ L := sub_mem (div_mem (hv 1) h1) (div_mem (mul_mem (mul_mem n2 h2) (hv 2)) q)
  have e2 : v 2 / α ^ 2 ∈ L := div_mem (hv 2) q
  have e3 : v 3 - 2 * δ * v 4 ∈ L := sub_mem (hv 3) (mul_mem (mul_mem n2 h3) (hv 4))
  show thf α d δ v a ∈ L
  fin_cases a
  · exact sub_mem (sub_mem (sub_mem (sub_mem (hv 0) (mul_mem e1 h2)) (mul_mem e2 (pow_mem h2 2))) (mul_mem e3 h3)) (mul_mem (hv 4) (pow_mem h3 2))
  · exact e1
  · exact e2
  · exact e3
  · exact hv 4

section

variable {σ : Type} {E Hs : Finset (MvPolynomial σ ℚ)} {O : Type} {m : ℕ} {K γ : ℝ} {u z : Fin m → ℝ} {q : Fin m → Option O} {g : Basic E Hs → O → Fin 4 → ℝ}

theorem wv_reg {w : Basic E Hs → Fin 4 → ℝ} (h : ∀ i, Reg E Hs fun y => w y i) (a : Fin 5) : Reg E Hs fun y => Wv4 (w y) a := by
  fin_cases a
  · exact ((reg_rat ⟨-19, by norm_num⟩).sub (h 1)).add (h 3)
  · exact h 0
  · exact Reg.one.add (h 1)
  · exact h 2
  · exact Reg.one

variable (Pn : Pn4 K γ u z q) (hK : IsRat K) (hu : ∀ j, IsRat (u j)) (hz : ∀ j, IsRat (z j)) (alg : ∀ o i, Reg E Hs fun y => g y o i) (good : ∀ y, Good4 u z q (g y))

include hu hz alg

theorem Z_reg (j : Fin m) : Reg E Hs fun y => Z4 u z q (g y) j := by
  have hu' := fun j => isRat_iff.1 (hu j)
  have hz' := fun j => isRat_iff.1 (hz j)
  have n19 : (19 : ℝ) ∈ RQ := ofNat_mem RQ 19
  have n20 : (20 : ℝ) ∈ RQ := ofNat_mem RQ 20
  unfold Z4
  rcases q j with _ | f
  · exact reg_rq (add_mem (sub_mem n19 (pow_mem (hu' j) 2)) (div_mem (one_mem _) n20))
  · exact (reg_rq (sub_mem n19 (pow_mem (hu' j) 2))).sub ((((alg f 0).mul (reg_rq (hu' j))).add ((alg f 1).mul (reg_rq (sub_mem (pow_mem (hu' j) 2) (one_mem _))))).add ((alg f 2).mul (reg_rq (hz' j))) |>.add (alg f 3))

include Pn

theorem ab_reg (j : Fin m) : (Reg E Hs fun y => a4 u z q (g y) j) ∧ Reg E Hs fun y => b4 u z q (g y) j := by
  have hz' := fun j => isRat_iff.1 (hz j)
  have n7 : (7 : ℝ) ∈ RQ := ofNat_mem RQ 7
  have Z := Z_reg (q := q) hu hz alg j
  have b := abs_le.1 (Pn.z1 j)
  exact ⟨(Z.add (reg_rq (mul_mem n7 (hz' j)))).div (reg_rq (add_mem n7 (hz' j))) fun _ => by linarith [b.1], (Z.sub (reg_rq (mul_mem n7 (hz' j)))).div (reg_rq (sub_mem n7 (hz' j))) fun _ => by linarith [b.2]⟩

omit Pn hu hz alg in
theorem abe_reg {a : Basic E Hs → ℝ} (h : Reg E Hs a) (r : ∀ y, Rg (a y)) : (Reg E Hs fun y => Al (a y)) ∧ (Reg E Hs fun y => Be (a y)) ∧ Reg E Hs fun y => er (a y) := by
  have n : ∀ k : ℕ, (k : ℝ) ∈ RQ := fun k => natCast_mem RQ k
  have h1 : Reg E Hs fun y => Al (a y) := by
    have : (fun y => Al (a y)) = fun y => (((27 : ℕ) : ℝ) + ((5 : ℕ) : ℝ) * a y) / ((42 : ℕ) : ℝ) := funext fun y => by rw [Al_eq (r y)]; push_cast; rfl
    rw [this]; exact ((reg_rq (n 27)).add ((reg_rq (n 5)).mul h)).div (reg_rq (n 42)) fun _ => by norm_num
  have h2 : Reg E Hs fun y => Be (a y) := by
    have : (fun y => Be (a y)) = fun y => (a y - ((3 : ℕ) : ℝ)) / ((42 : ℕ) : ℝ) := funext fun y => by unfold Be; push_cast; rfl
    rw [this]; exact (h.sub (reg_rq (n 3))).div (reg_rq (n 42)) fun _ => by norm_num
  refine ⟨h1, h2, ?_⟩
  have : (fun y => er (a y)) = fun y => ((3 : ℕ) : ℝ) - Be (a y) / Al (a y) := funext fun y => by unfold er; push_cast; rfl
  rw [this]; exact (reg_rq (n 3)).sub (h2.div h1 fun y => (Al0 _).ne')

include hK good

/-- the columns of the window are regular -/
theorem col_reg (t : Fin (7 * m)) : Reg E Hs fun y => cx K u (a4 u z q (g y)) (b4 u z q (g y)) t := by
  unfold cx
  refine (reg_rat (hu _)).add ?_
  generalize (⟨(t : ℕ) / 7, _⟩ : Fin m) = j
  generalize (⟨(t : ℕ) % 7, _⟩ : Fin 7) = i
  have ea := abe_reg (ab_reg Pn hu hz alg j).1 fun y => (Pn.ex (good y)).ra j
  have eb := abe_reg (ab_reg Pn hu hz alg j).2 fun y => (Pn.ex (good y)).rb j
  have K0 : ∀ y : Basic E Hs, K ≠ 0 := fun y => (Pn.ex (good y)).Kn
  unfold ofs
  refine Reg.div ?_ (reg_rat hK) K0
  fin_cases i
  · exact reg_rat (x := (-3 : ℝ)) ⟨-3, by norm_num⟩
  · exact reg_rat (x := (-(20 / 7) : ℝ)) ⟨-(20 / 7), by norm_num⟩
  · exact reg_rat (x := (0 : ℝ)) ⟨0, by norm_num⟩
  · exact (reg_rat ⟨20 / 21, by norm_num⟩).mul eb.2.2
  · exact ea.2.2
  · exact reg_rat (x := (80 / 21 : ℝ)) ⟨80 / 21, by norm_num⟩
  · exact reg_rat (x := (4 : ℝ)) ⟨4, by norm_num⟩

/-- the caps of the window are regular -/
theorem cap_reg (k : Fin m × Bool) (a : Fin 5) : Reg E Hs fun y => (Dc K u (a4 u z q (g y)) (b4 u z q (g y)) k).vec a := by
  have K0 : ∀ y : Basic E Hs, K ≠ 0 := fun y => (Pn.ex (good y)).Kn
  have n : ∀ k : ℕ, Reg E Hs fun _ => (k : ℝ) := fun k => reg_rq (natCast_mem RQ k)
  have n2 : Reg E Hs fun _ => (2 : ℝ) := by have := n 2; push_cast at this; exact this
  have n7 : Reg E Hs fun _ => (7 : ℝ) := by have := n 7; push_cast at this; exact this
  obtain ⟨j, _ | _⟩ := k
  · have b := (ab_reg Pn hu hz alg j).2
    obtain ⟨e1, e2, -⟩ := abe_reg b fun y => (Pn.ex (good y)).rb j
    have rK : Reg E Hs fun _ => 21 / 20 * K := reg_rq (mul_mem (isRat_iff.1 ⟨21 / 20, by norm_num⟩) (isRat_iff.1 hK))
    have rK2 : Reg E Hs fun _ => (21 / 20 * K) ^ 2 := reg_rq (pow_mem (mul_mem (isRat_iff.1 ⟨21 / 20, by norm_num⟩) (isRat_iff.1 hK)) 2)
    have ru := reg_rat (E := E) (H := Hs) (hu j)
    have ru2 : Reg E Hs fun _ => u j ^ 2 := reg_rq (pow_mem (isRat_iff.1 (hu j)) 2)
    have e := fun y => congrFun (Dm_v (K0 y) u (a4 u z q (g y)) (b4 u z q (g y)) j) a
    simp only [e]
    fin_cases a
    · exact (((e1.mul rK2).mul ru2).sub ((e2.mul rK).mul ru)).sub (n7.mul b)
    · exact (((n2.mul e1).mul rK2).mul ru).neg.add (e2.mul rK)
    · exact e1.mul rK2
    · exact (n7.sub b).neg
    · exact Reg.one
  · have b := (ab_reg Pn hu hz alg j).1
    obtain ⟨e1, e2, -⟩ := abe_reg b fun y => (Pn.ex (good y)).ra j
    have rK := reg_rat (E := E) (H := Hs) hK
    have rK2 : Reg E Hs fun _ => K ^ 2 := reg_rq (pow_mem (isRat_iff.1 hK) 2)
    have ru := reg_rat (E := E) (H := Hs) (hu j)
    have ru2 : Reg E Hs fun _ => u j ^ 2 := reg_rq (pow_mem (isRat_iff.1 (hu j)) 2)
    have e := fun y => congrFun (Dp_v (K0 y) u (a4 u z q (g y)) (b4 u z q (g y)) j) a
    simp only [e]
    fin_cases a
    · exact (((e1.mul rK2).mul ru2).sub ((e2.mul rK).mul ru)).sub (n7.mul b)
    · exact (((n2.mul e1).mul rK2).mul ru).neg.add (e2.mul rK)
    · exact e1.mul rK2
    · exact n7.sub b
    · exact Reg.one

end

end PT4.Fm
