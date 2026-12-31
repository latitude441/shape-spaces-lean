/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryType.Rank

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

From the thin family to a full neighbourhood.
The shapes are w f (the vertices of the facet; they depend only on the planes P modulo tau) and one further vector for each plane P e, on P e = 0 (`geo`; three free numbers G e). The thin family is P = P' + c(P') tau (`thn`). `thin`: if on the thin family, near (P1', G1), the independent subsets of the window vectors do not change, then for ALL P near P1 the zero vectors of each extreme form of the window at (P1, G1) lie in a hyperplane. With `lc` the lattice is constant on a full neighbourhood.

Let n be extreme with zeros A. By `loc1` the sides and caps in A use the height of one pin j0. For P near P1 there is a member of the thin family with the same w and the same height of j0 (move G along one line, `shift`), so A without the further vectors is the same list in both. If A has no further vector: done. A has at most one, g_e (`apart`). If the others have rank <= 3: done. If they have rank 4 then n is 0 at g_e(G) for all G near G1 that keep the height of a pin j of e; so n = al P1 e + be (pin j) (`two_forms`). Both numbers are >= 0 (look at a cap of the pin j and at a vertex on the plane e). If both are > 0 then the pin is 0 at all zeros of n and not a multiple of n; so one is 0 and n is the plane P1 e or the pin, which have constant zeros.

Notes on the statements. All hypotheses are at one point (P1, G1) or are continuity there; c is any function that is continuous at P1'. No cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Facet every type: thin

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module Matrix PT4.Arith PT4.Per Filter Topology

namespace PT4.Pb

open PT4.Fv (E5)

open PT4.Fk (dv dv_dot vd vd_apply)

open PT4.Fb

noncomputable def cfg {I V : Type} (w : V → Fin 4 → ℝ) (P : I → E5) (G : I → Fin 3 → ℝ) : V ⊕ I → Fin 4 → ℝ := Sum.elim w fun e => geo (P e) (G e)

def thn {I : Type} (c : (I → E5) → I → ℝ) (P : I → E5) : I → E5 := fun e => P e + c P e • tauv

theorem shift_self (r : E5) (u z : ℝ) (G : Fin 3 → ℝ) : shift r u z G (gm4 (geo r G) u z) = G := by
  ext i; fin_cases i <;> simp [shift]

theorem geo_aff (n r : E5) (G D : Fin 3 → ℝ) (s : ℝ) : n ⬝ᵥ Wv4 (geo r (G + s • D)) - n ⬝ᵥ Wv4 (geo r G) = s * (n ⬝ᵥ Wv4 (geo r (G + D)) - n ⬝ᵥ Wv4 (geo r G)) := by
  simp only [dotW, geo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem hgt1 {r : E5} (r0 : r 0 ≠ 0) {u z : ℝ} (hu : u - r 1 / r 0 ≠ 0) (G : Fin 3 → ℝ) (s : ℝ) :
    gm4 (geo r (G + s • ![-((u ^ 2 - r 2 / r 0) / (u - r 1 / r 0)), 1, 0])) u z = gm4 (geo r G) u z := by
  have c1 : (u ^ 2 - r 2 / r 0) / (u - r 1 / r 0) * (u - r 1 / r 0) = u ^ 2 - r 2 / r 0 := div_mul_cancel₀ _ hu
  generalize (u ^ 2 - r 2 / r 0) / (u - r 1 / r 0) = k at c1
  have c1 : k * (u * r 0 - r 1) = u ^ 2 * r 0 - r 2 := by field_simp at c1; linear_combination c1
  simp only [gm4, geo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination (-s) * c1

theorem hgt2 {r : E5} (r0 : r 0 ≠ 0) {u z : ℝ} (hu : u - r 1 / r 0 ≠ 0) (G : Fin 3 → ℝ) (s : ℝ) :
    gm4 (geo r (G + s • ![-((z - r 3 / r 0) / (u - r 1 / r 0)), 0, 1])) u z = gm4 (geo r G) u z := by
  have c1 : (z - r 3 / r 0) / (u - r 1 / r 0) * (u - r 1 / r 0) = z - r 3 / r 0 := div_mul_cancel₀ _ hu
  generalize (z - r 3 / r 0) / (u - r 1 / r 0) = k at c1
  have c1 : k * (u * r 0 - r 1) = z * r 0 - r 3 := by field_simp at c1; linear_combination c1
  simp only [gm4, geo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination (-s) * c1

end PT4.Pb
