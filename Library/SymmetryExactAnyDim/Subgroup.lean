/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.Base
public import Library.SymmetryExactAnyDim.States
public import Library.SymmetryExactAnyDim.Algebraic
public import Library.SymmetryExactAnyDim.Statement

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

`SubPoly rho S N`: there is a d-polytope v with more than N vertices, an injective homomorphism s of G into the automorphisms of its face lattice, and a homeomorphism Th of the class space of v onto S, such that (b) a relabelling by s g acts on the classes as g acts on S, (d) there are realizations W y in all classes, continuous in y, that the given isometries permute: rho g (W y a) = W (g y) (s g a).

Theorem a without "no other automorphism", in every dimension with the host lemma.
Take the algebraic conjugate A = P rho P^(-1), an invariant polytope v0 of A with algebraic vertices and more than |G| vertices, so with more than |G| complete flags. For Q = P^(-1) v0 the isometries rho g permute the vertices and 0 is inside, so only 1 keeps a complete flag, and an element that takes a flag to a neighbour is a reflection. This gives the base polytope and the condition at the mirror edges. The states are S^, with the coordinates t/(1+t^2), 1/(1+t^2) as bounded ones. The assembly gives w; put W y = P^(-1) w(y).

Notes on the statements. The conclusion is weaker than `SymPoly` in one point only: s is injective into the group of the lattice, not onto. No cited theorem.

=== STATEMENTS
* flag_many : Each vertex is in a complete flag
* flg_flag : a complete flag in the words
-/

/-! # Symmetry exact any dim: subgroup

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.G

set_option linter.unusedSectionVars false

namespace PT4.Syd

open PT4.GConv PT4.Mk PT4.Dm.Prm

open PT4.Pa (RA raI ra_rat iv iv_mul eqm eqm_apply)

open PT4Fin (Eh hom)

open PT4.Fp PT4.Fdm

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.iv)

open PT4.Dm (EV)

open PU6 (IsPolytope IsCombIso IsProjIso)

/-! ## 1. Small pieces -/
/-- each vertex is in a complete flag -/
theorem flag_many {V : Type} [Fintype V] {D : ℕ} {v : V → Fin (D + 1) → ℝ} (hv : IsPolytope v) : Fintype.card V ≤ Nat.card (Flg (hom v) (D + 1)) := by
  classical
  have h0 : Vf (hom v) ∅ := vf_empty _
  have key : ∀ i : V, ∃ g : Flg (hom v) (D + 1), g.1 1 = {i} := fun i => by
    have h1 : Vf (hom v) {i} := (isFace_vf _ _).1 (PT4Fin.face_vertex _ hv.2 i)
    have r1 : rk (hom v) {i} = 1 := by
      unfold rk; rw [Set.image_singleton]
      exact finrank_span_singleton fun e => one_ne_zero (congrArg Prod.fst e : (1 : ℝ) = 0)
    obtain ⟨Z, c, e⟩ := ch_down h0 1 {i} h1 r1
    obtain ⟨g, hg⟩ := flag_through (rk_univ hv) (by omega : 1 ≤ D + 1) c
    exact ⟨g, (hg 1 le_rfl).trans e⟩
  choose f hf using key
  have inj : Function.Injective f := fun i j h => by
    have := hf i; rw [h, hf j] at this; exact (Set.singleton_injective this).symm
  have := Fintype.ofFinite (Flg (hom v) (D + 1))
  rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_of_injective f inj

/-- a complete flag in the words of PT4SydFlag -/
theorem flg_flag {V : Type} [Fintype V] {D : ℕ} {v q : V → Fin (D + 1) → ℝ} (hv : IsPolytope v) (hq : ∀ Z, PU6.IsFace v Z → PU6.IsFace q Z) (f : Flg (hom v) (D + 1)) : Flag q (D + 1) fun i => f.1 (i.1 + 1) where
  face i := hq _ ((isFace_vf _ _).2 (f.2.1.1 _ (by omega)).1)
  ne i := by
    rw [Set.nonempty_iff_ne_empty]; intro e
    have := (f.2.1.1 (i.1 + 1) (by omega)).2
    have e' : f.1 (i.1 + 1) = ∅ := e
    rw [e'] at this; unfold rk at this; rw [Set.image_empty, Submodule.span_empty, finrank_bot] at this; omega
  prop i := by
    intro e
    have := (f.2.1.1 (i.1 + 1) (by omega)).2
    have e' : f.1 (i.1 + 1) = Set.univ := e
    rw [e', rk_univ hv] at this; omega
  mono i j h := by
    refine lt_of_le_of_ne (f.2.1.2 _ _ (by have := Fin.lt_def.1 h; omega) (by omega)) fun e => ?_
    have h1 := (f.2.1.1 (i.1 + 1) (by omega)).2
    have h2 := (f.2.1.1 (j.1 + 1) (by omega)).2
    have e' : f.1 (i.1 + 1) = f.1 (j.1 + 1) := e
    rw [e', h2] at h1; have := Fin.lt_def.1 h; omega

section

variable {st : Type} {E0 H0 : Finset (MvPolynomial st ℚ)}

/-- the bounded coordinates of a state -/
noncomputable def zeB (y : PT4.Ari.Basic E0 H0) (j : st × Bool) : ℝ := (if j.2 then y.1 j.1 else 1) / (1 + y.1 j.1 ^ 2)

theorem den_pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

theorem zeB_reg (j) : Reg E0 H0 fun y => zeB y j := by
  have d : Reg E0 H0 fun y => 1 + y.1 j.1 ^ 2 := Reg.one.add (PT4.Fdm.pow_reg (Reg.coord _) 2)
  rcases j with ⟨i, b⟩
  cases b
  · exact Reg.one.div d fun y => (den_pos _).ne'
  · exact (Reg.coord i).div d fun y => (den_pos _).ne'

theorem zeB_abs (y : PT4.Ari.Basic E0 H0) (j) : |zeB y j| ≤ 1 := by
  rcases j with ⟨i, b⟩
  unfold zeB
  rw [abs_div, abs_of_pos (den_pos _), div_le_one (den_pos _)]
  cases b
  · show |(1 : ℝ)| ≤ _; rw [abs_one]; nlinarith [sq_nonneg (y.1 i)]
  · show |y.1 i| ≤ _; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y.1 i - 1), sq_nonneg (y.1 i + 1)]

theorem zeB_back (y : PT4.Ari.Basic E0 H0) (i) : y.1 i = zeB y (i, true) / zeB y (i, false) := by
  have := (den_pos (y.1 i)).ne'
  show y.1 i = (y.1 i / (1 + y.1 i ^ 2)) / (1 / (1 + y.1 i ^ 2))
  field_simp

theorem zeB_inj : Function.Injective (zeB (E0 := E0) (H0 := H0)) := fun y y' h => Subtype.ext (funext fun i => by rw [zeB_back, h, ← zeB_back])

theorem zeB_c (Z : Type) [TopologicalSpace Z] (f : Z → PT4.Ari.Basic E0 H0) (h : ∀ j, Continuous fun z => zeB (f z) j) : Continuous f := by
  refine continuous_induced_rng.2 (continuous_pi fun i => ?_)
  have e : (fun z => (f z).1 i) = fun z => zeB (f z) (i, true) / zeB (f z) (i, false) := funext fun z => zeB_back _ _
  show Continuous fun z => (f z).1 i
  rw [e]
  exact (h _).div (h _) fun z => (div_pos one_pos (den_pos _)).ne'

end

/-! ## 2. The linear picture of the group -/
theorem rho_lin {G : Type} [Group G] [Finite G] {d : ℕ} (ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d)) :
    ∃ (A : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))) (B : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)), (∀ g k a, IsAlgebraic ℚ (A g (Pi.single k 1) a)) ∧ ∀ g x, ρ g (pE (B.symm x)) = pE (B.symm (A g x)) := by
  classical
  let ι : (Fin d → ℝ) ≃ₗ[ℝ] Ed d := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
  let r : G → (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := fun g => ι.trans ((ρ g).toLinearEquiv.trans ι.symm)
  have r1 : ∀ g x, ι (r g x) = ρ g (ι x) := fun g x => ι.apply_symm_apply _
  have rm : ∀ g h x, r (g * h) x = r g (r h x) := fun g h x => ι.injective (by rw [r1, r1, r1, map_mul]; rfl)
  have ro : ∀ x, r 1 x = x := fun x => ι.injective (by rw [r1, map_one]; rfl)
  let M : G → Matrix (Fin d) (Fin d) ℝ := fun g => LinearMap.toMatrix' (r g).toLinearMap
  have Mv : ∀ g x, M g *ᵥ x = r g x := fun g x => LinearMap.toMatrix'_mulVec _ _
  have mext : ∀ {M N : Matrix (Fin d) (Fin d) ℝ}, (∀ x, M *ᵥ x = N *ᵥ x) → M = N := fun h => Matrix.toLin'.injective (LinearMap.ext h)
  obtain ⟨Y, P, Ya, Pd, YP⟩ := rep_alg M (mext fun x => by rw [Mv, ro, Matrix.one_mulVec]) fun g h => mext fun x => by rw [← Matrix.mulVec_mulVec, Mv, Mv, Mv, rm]
  let B := eqm Pd
  have BY : ∀ g x, B (r g (B.symm x)) = Y g *ᵥ x := fun g x => by
    rw [eqm_apply, ← Mv, Matrix.mulVec_mulVec, ← YP, ← Matrix.mulVec_mulVec]
    congr 1; exact B.apply_symm_apply x
  let A : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) :=
    { toFun := fun g => B.symm.trans ((r g).trans B)
      map_one' := LinearEquiv.ext fun x => by show B (r 1 (B.symm x)) = x; rw [ro, B.apply_symm_apply]
      map_mul' := fun g h => LinearEquiv.ext fun x => by show B (r (g * h) (B.symm x)) = B (r g (B.symm (B (r h (B.symm x))))); rw [B.symm_apply_apply, rm] }
  refine ⟨A, B, fun g k a => ?_, fun g x => ?_⟩
  · have : A g (Pi.single k 1) a = Y g a k := by
      show B (r g (B.symm (Pi.single k 1))) a = _
      rw [BY]; simp
    rw [this]; exact Ya g a k
  · show ρ g (ι (B.symm x)) = ι (B.symm (B (r g (B.symm x))))
    rw [B.symm_apply_apply, r1]

end PT4.Syd
