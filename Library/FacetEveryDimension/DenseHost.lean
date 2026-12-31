/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Host
public import Library.FacetEveryDimension.Facts
public import Library.FacetEveryDimension.Parabola

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

`EndE` and `DenseHostA (r + 5)` WITH NO HYPOTHESIS: the host lemma, dense form for algebraic centres, in R^m for each m >= 5.
Let P0 = p0 + c(p0) h0 be an algebraic star. Part 2 gives the vertices w P of all stars near it, with one table. `winFacts`, `parEx`: a window with the strict conditions at P0. `oneWin`: in each open N with p0 in N there are P1 and rational G such that for all P' near P1 all stars near the thin star of P' have one window lattice. So P1 is in the interior of the good centres: let (h_j; p_j) be a finite algebraic list near (h0; P2), P2 the thin star of P'. Take algebraic u0 with h0 . u0 = 1 and L_j y = y + ((h_j - h0) . y) u0. Then h_j y = h0 L_j y and p_j y = p'_j L_j y with p' = p - (p . u0 / h . u0)(h - h0), near P2 and algebraic. `hostList` serves (h0; p'_j), and `Served.gl` gives (h_j; p_j).

Notes on the statements. No hypothesis is left. No cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Facet every dimension: dense host

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Dm.W

open PT4.Dm

open PT4.Pa (RA raI ra_rat ra_dot)

theorem SameL.symm {U E : Type} [AddCommGroup E] [Module ℝ E] {x x' : U → E} (h : SameL x x') : SameL x' x := ⟨h.2, h.1⟩

theorem SameL.trans {U E : Type} [AddCommGroup E] [Module ℝ E] {x x' x'' : U → E} (h : SameL x x') (h' : SameL x' x'') : SameL x x'' := by
  constructor
  · intro φ hφ
    obtain ⟨φ1, a, b⟩ := h.1 φ hφ
    obtain ⟨φ2, a', b'⟩ := h'.1 φ1 a
    exact ⟨φ2, a', fun i => (b' i).trans (b i)⟩
  · intro φ hφ
    obtain ⟨φ1, a, b⟩ := h'.2 φ hφ
    obtain ⟨φ2, a', b'⟩ := h.2 φ1 a
    exact ⟨φ2, a', fun i => (b' i).trans (b i)⟩

section

variable {μ : ℕ}

/-- the forms of the member (h; p) after the change of h to h0 -/
noncomputable def back {I : Type} (h0 u0 h : EV μ) (p : I → EV μ) : I → EV μ := fun e => p e - (p e ⬝ᵥ u0 / h ⬝ᵥ u0) • (h - h0)

theorem back_iso {I : Type} {h0 u0 : EV μ} (hu : h0 ⬝ᵥ u0 = 1) (h : EV μ) (hh : h ⬝ᵥ u0 ≠ 0) (p : I → EV μ) :
    ∃ L : EV μ ≃ₗ[ℝ] EV μ, (∀ y, h ⬝ᵥ y = h0 ⬝ᵥ L y) ∧ ∀ e y, p e ⬝ᵥ y = back h0 u0 h p e ⬝ᵥ L y := by
  let F : EV μ →ₗ[ℝ] EV μ := LinearMap.id + (vd (h - h0)).smulRight u0
  have hF : ∀ y, F y = y + ((h - h0) ⬝ᵥ y) • u0 := fun y => rfl
  have k : (h - h0) ⬝ᵥ u0 = h ⬝ᵥ u0 - 1 := by rw [sub_dotProduct, hu]
  have k1 : ∀ y, (h - h0) ⬝ᵥ F y = (h - h0) ⬝ᵥ y * h ⬝ᵥ u0 := fun y => by rw [hF, dotProduct_add, dotProduct_smul, k, smul_eq_mul]; ring
  have inj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have a := k1 y
    rw [hy, dotProduct_zero] at a
    have b := (mul_eq_zero.1 a.symm).resolve_right hh
    rw [hF, b, zero_smul, add_zero] at hy; exact hy
  refine ⟨LinearEquiv.ofInjectiveOfFinrankEq F inj rfl, fun y => ?_, fun e y => ?_⟩
  · show _ = h0 ⬝ᵥ F y
    rw [hF, dotProduct_add, dotProduct_smul, hu, sub_dotProduct, smul_eq_mul]; ring
  · show _ = back h0 u0 h p e ⬝ᵥ F y
    unfold back
    rw [sub_dotProduct, smul_dotProduct, k1, hF, dotProduct_add, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    field_simp; ring

end

end PT4.Dm.W
