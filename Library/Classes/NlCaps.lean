/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Classes.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The caps C0 that belong to columns (domino caps cdom t s, caps cD i, cX i), by the height of their centres.
Twice the height of the centre is 2(P + 1 + 4s + 2(t mod 2)) + 1 for cdom t s, 2(P + 15 + 3(i mod 3)) for cD i, 2(P + 24 + 3(i mod 4)) for cX i, with P = M1 or M1 + 60. So equal heights force the same kind (and the same s), and the numbers t, t' (i, i') are equal modulo 2, 3 or 4; hence they are equal or differ by at least 2. All these heights are in M1 + [0, 200). A domino cap at three consecutive integer columns has la = 1, mu = 1/2; cD has 1/2, 1; cX has 1/3, 1.

Notes on the statements. `kd d = some (kind, number)` for the column caps and none for the row caps and the three level caps. `rk` numbers the other caps of C0 by at most 8 (M1 + 101) values, independent of N1.

=== STATEMENTS
* kd, rk, e2, kd_inj, rk_inj, cen, kd_eq, Std, lm, lm_eq : Their vertices are vectors of R^5: column sides (sides of a polygon with the vertices (x, x^2), x in a list of columns: the integers 0, .., L = N1 + 100 and a finite set X of non-integers), row sides (the same for the integers 0, .., M1 + 100), caps C0 (functions la (x-c)^2 + mu (z-d)^2 - rho from a list `cap0` with names d in `Ix0`) and finitely many caps of a system. A cap is a column cap if it is cdom t s, cD i or cX i. `kd d` is (kind, number) for a column cap and none for another cap of C0;
-/

/-! # Classes: nl caps

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Arith

namespace PT4.Nls

/-- kind and number of a column cap -/
def kd : Ix0 → Option (Fin 5 × ℕ)
  | .cdom t s => some (⟨s, by omega⟩, t)
  | .cD i => some (3, i)
  | .cX i => some (4, i)
  | _ => none

/-- number of a cap that is not a column cap -/
def rk (M1 : ℕ) : Ix0 → Fin 8 × Fin (M1 + 101)
  | .rdom z s => (⟨s, by omega⟩, ⟨min z (M1 + 100), by omega⟩)
  | .rD j => (3, ⟨min j (M1 + 100), by omega⟩)
  | .rX j => (4, ⟨min j (M1 + 100), by omega⟩)
  | .L1 => (5, 0)
  | .L2 => (6, 0)
  | .L3 => (7, 0)
  | _ => (0, 0)

/-- twice the height of the centre -/
def e2 (N1 M1 c : ℕ) : Ix0 → ℕ
  | .cdom t s => 2 * (PC (N1 + c) M1 t + 1 + 4 * (s : ℕ) + 2 * (t % 2)) + 1
  | .cD i => 2 * (PC N1 M1 i + 15 + 3 * (i % 3))
  | .cX i => 2 * (PC N1 M1 i + 24 + 3 * (i % 4))
  | _ => 0

variable {N1 M1 : ℕ} {X : Finset ℝ}

theorem kd_inj {d d' : Ix0} {p : Fin 5 × ℕ} (h : kd d = some p) (h' : kd d' = some p) : d = d' := by
  rcases d with ⟨z, s⟩ | j | j | ⟨t, s⟩ | i | i | _ | _ | _ <;> rcases d' with ⟨z', s'⟩ | j' | j' | ⟨t', s'⟩ | i' | i' | _ | _ | _ <;>
    simp only [kd, Option.some.injEq, reduceCtorEq] at h h' <;> subst h <;> simp only [Prod.mk.injEq, Fin.ext_iff] at h' <;> simp at h' ⊢ <;> omega

theorem rk_inj {k : ℕ} {d d' : Ix0} (o : d.Ok N1 M1 k) (o' : d'.Ok N1 M1 k) (h : kd d = none) (h' : kd d' = none) (e : rk M1 d = rk M1 d') : d = d' := by
  rcases d with ⟨z, s⟩ | j | j | ⟨t, s⟩ | i | i | _ | _ | _ <;> rcases d' with ⟨z', s'⟩ | j' | j' | ⟨t', s'⟩ | i' | i' | _ | _ | _ <;>
    simp only [kd, reduceCtorEq] at h h' <;> simp only [Ix0.Ok] at o o' <;> simp only [rk, Prod.mk.injEq, Fin.ext_iff] at e <;> simp at e ⊢ <;> omega

theorem kd_bd {k : ℕ} {d : Ix0} {p : Fin 5 × ℕ} (o : d.Ok N1 M1 k) (h : kd d = some p) : p.2 < N1 + k + 100 := by
  rcases d with ⟨z, s⟩ | j | j | ⟨t, s⟩ | i | i | _ | _ | _ <;> simp only [kd, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> simp only [Ix0.Ok] at o <;> simp only <;> omega

theorem cen (d : Ix0) (h : (kd d).isSome) : 2 * (cap0 N1 M1 X d).d = (e2 N1 M1 X.card d : ℝ) := by
  rcases d with ⟨z, s⟩ | j | j | ⟨t, s⟩ | i | i | _ | _ | _ <;> simp [kd] at h <;> simp only [cap0, eC, eD, eX, e2] <;> push_cast <;> ring

theorem PC_or (e M t : ℕ) : PC e M t = M ∨ PC e M t = M + 60 := by unfold PC; split_ifs <;> simp

theorem e2_bd (c : ℕ) (d : Ix0) (h : (kd d).isSome) : 2 * M1 ≤ e2 N1 M1 c d ∧ e2 N1 M1 c d < 2 * M1 + 400 := by
  rcases d with ⟨z, s⟩ | j | j | ⟨t, s⟩ | i | i | _ | _ | _ <;> simp [kd] at h <;> simp only [e2]
  · rcases PC_or (N1 + c) M1 t with k | k <;> rw [k] <;> omega
  · rcases PC_or N1 M1 i with k | k <;> rw [k] <;> omega
  · rcases PC_or N1 M1 i with k | k <;> rw [k] <;> omega

/-- equal heights: the same kind, and the numbers are equal or not neighbours -/
theorem kd_eq {c : ℕ} {d d' : Ix0} {p p' : Fin 5 × ℕ} (h : kd d = some p) (h' : kd d' = some p') (e : e2 N1 M1 c d = e2 N1 M1 c d') : p.1 = p'.1 ∧ (p.2 / 2 = p'.2 / 2 → p.2 = p'.2) := by
  rcases d with ⟨z, s⟩ | j | j | ⟨t, s⟩ | i | i | _ | _ | _ <;> rcases d' with ⟨z', s'⟩ | j' | j' | ⟨t', s'⟩ | i' | i' | _ | _ | _ <;>
    simp only [kd, Option.some.injEq, reduceCtorEq] at h h' <;> subst h <;> subst h' <;> simp only [e2] at e <;> simp only [Fin.ext_iff]
  · rcases PC_or (N1 + c) M1 t with k | k <;> rcases PC_or (N1 + c) M1 t' with k' | k' <;> rw [k, k'] at e <;> exact ⟨by omega, fun q => by omega⟩
  · omega
  · omega
  · omega
  · rcases PC_or N1 M1 i with k | k <;> rcases PC_or N1 M1 i' with k' | k' <;> rw [k, k'] at e <;> exact ⟨by first | trivial | rfl | omega, fun q => by omega⟩
  · rcases PC_or N1 M1 i with k | k <;> rcases PC_or N1 M1 i' with k' | k' <;> rw [k, k'] at e <;> omega
  · omega
  · rcases PC_or N1 M1 i with k | k <;> rcases PC_or N1 M1 i' with k' | k' <;> rw [k, k'] at e <;> omega
  · rcases PC_or N1 M1 i with k | k <;> rcases PC_or N1 M1 i' with k' | k' <;> rw [k, k'] at e <;> exact ⟨by first | trivial | rfl | omega, fun q => by omega⟩

/-- the column caps with standard numbers la, mu -/
def Std (N1 : ℕ) (X : Finset ℝ) : Ix0 → Prop
  | .cdom t _ => col N1 X t = col N1 X (t - 1) + 1 ∧ col N1 X (t + 1) = col N1 X t + 1
  | _ => True

/-- la and mu of a kind -/
noncomputable def lm (k : Fin 5) : ℝ × ℝ := if k = 3 then (1 / 2, 1) else if k = 4 then (1 / 3, 1) else (1, 1 / 2)

theorem lm_eq {d : Ix0} {p : Fin 5 × ℕ} (h : kd d = some p) (s : Std N1 X d) : (cap0 N1 M1 X d).la = (lm p.1).1 ∧ (cap0 N1 M1 X d).mu = (lm p.1).2 := by
  rcases d with ⟨z, s'⟩ | j | j | ⟨t, s'⟩ | i | i | _ | _ | _ <;> simp only [kd, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · obtain ⟨a, b⟩ := s
    have n3 : (⟨(s' : ℕ), by omega⟩ : Fin 5) ≠ 3 := by simp only [ne_eq, Fin.ext_iff]; simp; omega
    have n4 : (⟨(s' : ℕ), by omega⟩ : Fin 5) ≠ 4 := by simp only [ne_eq, Fin.ext_iff]; simp; omega
    simp only [cap0, eC, lm, ite_eq_right n3, ite_eq_right n4, b, a]
    constructor <;> norm_num
  · simp [cap0, eD, lm]
  · simp [cap0, eX, lm]

theorem mu_pos1 (d : Ix0) : 0 < (cap0 N1 M1 X d).mu := by
  rcases d with ⟨z, s⟩ | j | j | ⟨t, s⟩ | i | i | _ | _ | _ <;> simp [cap0, eC, eD, eD', eX, eX']

end PT4.Nls
