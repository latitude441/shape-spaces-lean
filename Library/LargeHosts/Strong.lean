/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.BasicSys.Defs
public import Library.DimFour.Defs
public import Library.FacetAllDim.Def
public import Library.FacetEveryDimension.Defs
public import Library.FacetEveryDimension.Open
public import Library.FacetFamilyDim.Host
public import Library.FacetGeneric.Shift
public import Library.FacetLists.Reg
public import Library.LargeHosts.Boxes
public import Library.NamelessSpaces.HostStrong

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
(1) `gamReg`: the shift of the centre (k₀, b₀) to (0, 0) has an integer matrix, because k₀ and b₀ are integers. So after the shift the vertex vectors are still regular functions on the basic set.
(2) `star_ne`: a star has at least one form p_i. Without a form p_i every vector z with h(z) = 0 satisfies all conditions p_i(z) ≥ 0, and so does -z; but the cone of a star contains no line. The vector h(e₁)e₀ - h(e₀)e₁ is on h = 0, so it is 0, so h(e₀) = 0; then e₀ is on h = 0, and e₀ ≠ 0.

Notes on the statements. No cited theorem.

=== STATEMENTS
* gamReg : the shift of the centre keeps regular functions.
* star_ne : the list of the forms p_i of a star is not empty.
-/

/-! # Hosts of every large size: the shift is rational -/

open Module Matrix Filter Topology PT4.Ari

namespace PT4.Fdm.W.Big
open PT4.Dm PT4.Dm.W PT4.Fdm PT4.Cls PT4.Fdm.W
open PT4.Dim (F5 FF Ix Base one)
open PT4.Arith (Ell)
open PT4.Fp PT4.Fa
open PT4.Fm (IsRat)
open PT4.Pa (iv eqm)

/-- the shift is rational -/
theorem gamReg {r : ℕ} {s : Type} {E0 H0 : Finset (MvPolynomial s ℚ)} {θ : FF r ≃ₗ[ℝ] EV (r + 5)} (R : RatIso θ) (k0 b0 : ℕ) : RegMap E0 H0 fun _ => (sh r (k0 : ℝ) b0).trans θ := by
  have q : ∀ x : ℚ, Reg E0 H0 fun _ => (x : ℝ) := fun x => Reg.const x
  constructor
  · intro i a
    refine R.fwd (w := fun _ => sh r (k0 : ℝ) b0 (cE r i)) (fun m => ?_) (fun j => ?_) a
    · show Reg E0 H0 fun _ => PT4.Fb.thf 1 (-(k0 : ℝ)) (-(b0 : ℝ)) (cE r i).1 m
      have : ∃ x : ℚ, PT4.Fb.thf 1 (-(k0 : ℝ)) (-(b0 : ℝ)) (cE r i).1 m = x := by
        refine ⟨(![(if i = 0 then 1 else 0) + k0 * (if i = 1 then 1 else 0) + k0 ^ 2 * (if i = 2 then 1 else 0) + b0 * (if i = 3 then 1 else 0) + b0 ^ 2 * (if i = 4 then 1 else 0), (if i = 1 then 1 else 0) + 2 * k0 * (if i = 2 then 1 else 0), if i = 2 then 1 else 0, (if i = 3 then 1 else 0) + 2 * b0 * (if i = 4 then 1 else 0), if i = 4 then 1 else 0] : Fin 5 → ℚ) m, ?_⟩
        fin_cases i <;> fin_cases m <;> simp [PT4.Fb.thf, cE] <;> ring
      obtain ⟨x, hx⟩ := this
      rw [hx]; exact q x
    · show Reg E0 H0 fun _ => (cE r i).2 j
      simpa [cE] using q 0
  · intro j a
    refine R.fwd (w := fun _ => sh r (k0 : ℝ) b0 (PT4.Dim.pp j)) (fun m => ?_) (fun j' => ?_) a
    · have : (sh r (k0 : ℝ) b0 (PT4.Dim.pp j)).1 = 0 := map_zero (PT4.Fb.th (-(k0 : ℝ)) (-(b0 : ℝ)) _root_.one_pos)
      rw [this]; simpa using q 0
    · show Reg E0 H0 fun _ => (Pi.single j 1 : Fin r → ℝ) j'
      rw [Pi.single_apply]; split_ifs
      · simpa using q 1
      · simpa using q 0

/-- the list of the forms of a star is not empty -/
theorem star_ne {m : ℕ} {I : Type} [Fintype I] {h : EV (m + 2)} {p : I → EV (m + 2)} (S : Dm.Star h p) : Nonempty I := by
  by_contra k
  rw [not_nonempty_iff] at k
  have z := S.pt (h 1 • Pi.single 0 1 - h 0 • Pi.single 1 1) (by simp [dotProduct_sub, dotProduct_smul]; ring) fun e => k.elim e
  have a := congrFun z 0; have b := congrFun z 1
  simp at a b
  have := S.pt (Pi.single 0 1) (by simp [b]) fun e => k.elim e
  have := congrFun this 0
  simp at this

end PT4.Fdm.W.Big
