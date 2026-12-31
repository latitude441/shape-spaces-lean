/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Good
public import Library.FacetEveryDimension.CutGeo
public import Library.FacetEveryType.Alg
public import Library.FacetEveryType.HostDef
public import Library.FacetEveryType.Cut
public import Library.FacetEveryType.HostPol
public import Library.FacetEveryType.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

Parts 4 and 6, end: cuts with hosts at all corners, in every dimension.
Coordinates at the corner v: Y_m = H_(Hv v m) / e, Y_(D+1) = s. Then h_v / e = h0, H / e = Y_m, and E^r_l / e = (limit cut) - k_r t_l, where t_l = t_l(u_v) Y_(D+1) + e sum d_m Y_m has coefficients bounded for e <= 1. So for small c (k_r <= 4 c) all actual stars are in the good neighbourhood of the limit star, for all states j at once. Order of choice: tables (`good_tables`), then c, then e, all algebraic. A good star serves lists of each length with one neighbourhood, so sublists are served by the same numbers.

Notes on the statements. The only hypothesis on hosts is `DenseHostA (D + 2)`. No cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Facet every dimension: cut lists

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Dm.Ct

open PT4.Pa (RA raI ra_rat ra_dot ra_det ra_adj iv iv_mul mul_iv ra_iv iv_one iv_cont eqm eqm_apply eqm_symm)

section

variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}

variable {H : N → EV (D + 2)} {ph s : EV (D + 2)} {u : G → EV (D + 2)} {f : B → EV (D + 2)}

/-- the coordinates at a corner -/
noncomputable def Md (C : Comb D G N L B) (H : N → EV (D + 2)) (s : EV (D + 2)) (v : G) (e : ℝ) : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ :=
  fun i => Fin.lastCases (motive := fun _ => EV (D + 2)) s (fun m : Fin (D + 1) => e⁻¹ • H (C.Hv v m)) i

omit [Fintype G] [Fintype N] [Fintype L] [Fintype B] in
theorem Md_c (v : G) (e : ℝ) (y : EV (D + 2)) (m : Fin (D + 1)) : (Md C H s v e *ᵥ y) m.castSucc = e⁻¹ * (H (C.Hv v m) ⬝ᵥ y) := by
  show Md C H s v e m.castSucc ⬝ᵥ y = _
  unfold Md; rw [Fin.lastCases_castSucc, smul_dotProduct, smul_eq_mul]

omit [Fintype G] [Fintype N] [Fintype L] [Fintype B] in
theorem Md_4 (v : G) (e : ℝ) (y : EV (D + 2)) : (Md C H s v e *ᵥ y) (Fin.last (D + 1)) = s ⬝ᵥ y := by
  show Md C H s v e (Fin.last (D + 1)) ⬝ᵥ y = _
  unfold Md; rw [Fin.lastCases_last]

theorem _root_.PT4.Dm.Rlz.Md_det (R : Rlz C H ph s u f) (v : G) {e : ℝ} (e0 : e ≠ 0) : (Md C H s v e).det ≠ 0 := by
  intro h
  obtain ⟨y, y0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  obtain ⟨c, rfl⟩ := R.uk v y fun m => by
    have := congrFun hy m.castSucc
    rw [Md_c] at this
    exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero e0)
  have := congrFun hy (Fin.last (D + 1))
  rw [Md_4, dotProduct_smul, R.us, smul_eq_mul, mul_one] at this
  have c0 : c = 0 := this
  exact y0 (by rw [c0, zero_smul])

end

variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}

end PT4.Dm.Ct
