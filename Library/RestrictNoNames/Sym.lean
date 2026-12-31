/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.RestrictNoNames.Same
public import Library.RestrictNoNames.Rows

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

A LINEAR MAP THAT PERMUTES THE VERTEX RAYS OF ONE SYSTEM ON THE HOST IS A FACTOR TIMES THE IDENTITY. Let the system have at least one further column, all of them in the left half, a wide host and M1 >= 86; let the forms of the cells in the last column, and in the first and the last row at the columns >= N1, be >= 0 on all vertex vectors. Then each injective linear map Phi of R^5 with Phi(v) = l(v) v'(sigma v), l > 0, on the vertex vectors is a positive factor times the identity.
By `same_lin` Phi is a factor k times the identity on the column sides (the reflection is excluded by the left half), and k > 0. Let u3, u4 be the last two unit vectors, M = M1 + 100 the last row, and T(p, q) the form of the cell (p, q).
(1) If T(p, q) >= 0 on all vertices, so is T(p, q) o Phi; on the column sides it is k T(p, .), on the row sides it says that the point (T(p,q)(Phi u3), T(p,q)(Phi u4))/k satisfies the inequalities of the polygon B of the rows. The same holds for the inverse of Phi.
(2) In the last column p = L all rows are allowed. So q -> (T(L,q)(Phi u3), T(L,q)(Phi u4))/k is an affine map that carries B onto itself, so it is the identity or the reflection r -> M - r (`sym_rows`).
(3) At p = N1, N1 + 1 the rows 0 and M are allowed; so the shift of this map between p and L is 0 there, and as it is a polynomial of degree 2 in p with three zeros, it is 0. So Phi = k id, or Phi is k times the reflection of the rows.
(4) The reflection carries the caps cD(3j), of height M1 + 15, to vectors of caps of height M - M1 - 15 = 85. At most R + 5(4c+2) images are not standard column caps, and the heights of the column caps are at least M1 >= 86. So (3) leaves Phi = k id.

Notes on the statements. `gv` = the vertex vectors of a system; no polytope is needed here.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Restrict no names: sym

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.Red PT4.Arith PT4.Nls

open PT4.Cls (VV gv)

namespace PT4.Ng

section

variable {ι : Type} {N1 M1 c : ℕ} {X : Finset ℝ} {C : ι → Ell}

def u3 : Fin 5 → ℝ := ![0, 0, 0, 1, 0]

def u4 : Fin 5 → ℝ := ![0, 0, 0, 0, 1]

theorem TL_em (p q : ℝ) (w : Fin 3 → ℝ) : TL (pt p) (pt q) (em w) = w 0 + w 1 * p + w 2 * p ^ 2 := by
  show PT4.Red.T _ _ _ = _
  simp only [PT4.Red.T, pt, PT4.Nls.em, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

theorem TL_all (p q : ℝ) (e : Fin 5 → ℝ) : TL (pt p) (pt q) e = e 0 + e 1 * p + e 2 * p ^ 2 + e 3 * q + e 4 * q ^ 2 := by
  show PT4.Red.T _ _ _ = _
  simp only [PT4.Red.T, pt]; ring

variable {σ : VV ι N1 M1 c ≃ VV ι N1 M1 c} {Φ : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)} {l : VV ι N1 M1 c → ℝ}

end

end PT4.Ng
