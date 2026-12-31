/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyEveryType.StepDefs
public import Library.FacetFamilyEveryType.Good
public import Library.FacetFamilyEveryType.Depth
public import Library.FacetEveryType.Framered

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

THE WAY BACK FROM THE WINDOW TO EVERY STAR, FOR FAMILIES.

Notes on the statements. The box de is chosen before S, N and the family. No cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Facet family every type: framered

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Fm

export PT4.Pa (iv)

end PT4.Fm

open Module Matrix Filter Topology PT4.Ari

namespace PT4.Fm

open PT4.Fv PT4.Pa PT4.Fp PT4.Fa

open PT4.Fk (dv vd dv_dot vd_apply)

open PT4.Pb (tauv push thn)

open PT4.Pf

theorem inv_iv {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n ℝ) : B⁻¹ = iv B := by
  rw [inv_def, Ring.inverse_eq_inv']; rfl

theorem reg_rat {s : Type} {E H : Finset (MvPolynomial s ℚ)} {x : ℝ} (h : IsRat x) : Reg E H fun _ => x := by
  obtain ⟨r, rfl⟩ := h; exact Reg.const r

theorem rat_tau (l : Fin 5) : IsRat (tauv l) := by
  fin_cases l
  exacts [⟨1, by simp [tauv]⟩, ⟨0, by simp [tauv]⟩, ⟨1, by simp [tauv]⟩, ⟨0, by simp [tauv]⟩, ⟨18, by simp [tauv]⟩]

theorem reg_fr {s : Type} {E H : Finset (MvPolynomial s ℚ)} {A : Fin 5 → Fin 5 → ℝ} {a : ℝ} (hA : ∀ i j, IsRat (A i j)) (ha : IsRat a) (a0 : a ≠ 0) {h : Basic E H → E5} (hh : ∀ i, Reg E H fun y => h y i) (i j : Fin 5) :
    Reg E H fun y => fr A a (h y) i j := by
  simp only [fr, of_apply]
  refine (reg_rat (hA i j)).add ?_
  by_cases k : i = 0
  · simp only [k, ite_true]
    exact (((hh j).div (reg_rat ha) fun _ => a0).neg).sub (Reg.sum _ fun l => (reg_rat (rat_tau l)).mul (reg_rat (hA l j)))
  · simp only [k, ite_false]; exact Reg.zero

end PT4.Fm
