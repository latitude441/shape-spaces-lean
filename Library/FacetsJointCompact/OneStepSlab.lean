/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.SmallChanges

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

`SlabP F h D D'`: a slab (`SlabD`) with each form but those of the ends > 0 at (1, 0).

A slab with (6.1) is one step; the facets of the hull of two bodies.
`grow_of`: the linear map (t, v) -> (phi(v) + t/a, v); N = (1/a, 0), lam(N) = 1; the form (s, n) goes to (a s, n - a s phi), so its value at N is s. `hul_ext`: a form (s, n) >= 0 on the hull that is 0 at a vertex of each end is smallest at A on D and at B on D'; a facet has rank 4. A facet without a vertex in one end is the other end.

Notes on the statements. The bodies are lists of vectors in R^4 with phi = 1 (affine 3-space). No cited theorem.

=== STATEMENTS
* SlabP, grow_of : A slab with (6.1) is one step; the facets of the hull of two bodies. `SlabP F h D D'`: a slab (`SlabD`) with each form but those of the ends > 0 at (1, 0).
-/

/-! # Facets joint compact: one step slab

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jp

open PT4.Dm PT4.Jc PT4.Jl PT4.Fp PT4.Fdm

/-! ## 1. A slab with (6.1) is one step -/
/-- a slab with the condition (6.1): each form but those of the two ends is positive at the vector (1, 0) -/
def SlabP {S : Type} (F : Set (S → ℝ)) {n : ℕ} (h : S → EV n) {V V' : Type} (D : S → V → EV n) (D' : S → V' → EV n) : Prop :=
  ∃ (W Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (x : S → W → EV (n + 1)) (l : S → Φ → EV (n + 1)) (Z : Φ → W → Prop) (e : V → W) (e' : V' → W) (f0 f1 : Φ), SlabD F h D D' x l Z e e' f0 f1 ∧ ∀ y f, f ≠ f0 → f ≠ f1 → 0 < l y f ⬝ᵥ up 1 0

/-- **A SLAB WITH (6.1) IN THE HYPERPLANE h = 1 IS ONE STEP OF `GrowStep`** -/
theorem grow_of {S : Type} {F : Set (S → ℝ)} (hF : FunCls F) {V V' : Type} {φ : S → EV 4} {a : S → ℝ} {D : S → V → EV 4} {D' : S → V' → EV 4} (hφ : CV F φ) (ha : a ∈ F) (a0 : ∀ y, 0 < a y) (h1 : ∀ y v, φ y ⬝ᵥ D y v = 1) (h2 : ∀ y v, φ y ⬝ᵥ D' y v = 1) (H : SlabP F φ D D') :
    Grow F (fun y => a y • up 1 (-φ y)) (fun _ => up 1 0) (fun y v => up 1 (D y v)) fun y v => up 1 (D' y v) := by
  obtain ⟨W, Φ, _, _, x, l, Z, e, e', f0, f1, P, m⟩ := H
  have k : ∀ y, a y * ((a y)⁻¹ - φ y ⬝ᵥ 0) = 1 := fun y => by rw [dotProduct_zero, sub_zero, mul_inv_cancel₀ (a0 y).ne']
  have ia : (fun y => (a y)⁻¹) ∈ F := hF.inv _ ha fun y => (a0 y).ne'
  have tb : ∀ y (p q : EV 5), Tb (a y) (φ y) 0 p ⬝ᵥ T0 (a y)⁻¹ (φ y) 0 q = p ⬝ᵥ q := fun y => Tb_dot (k y)
  have nn : ∀ y, T0 (a y)⁻¹ (φ y) 0 (up 1 0) = up (a y)⁻¹ 0 := fun y => by rw [T0_up]; simp
  refine ⟨fun y v => by rw [up_dot]; simp, W, Φ, inferInstance, inferInstance, fun y w => T0 (a y)⁻¹ (φ y) 0 (x y w), fun y f => Tb (a y) (φ y) 0 (l y f), Z, e, e', f0, f1, fun y => up (a y)⁻¹ 0,
    ⟨fun y => pol_lin (P.fam.pol y) (Te _ _ _ _ (k y)) _ (tb y), fun y f w => by rw [tb]; exact P.fam.tab y f w, fun w => CV.T0 hF ia hφ (CV.zero hF) (P.fam.xr w), fun f => CV.Tb hF ha hφ (CV.zero hF) (P.fam.lr f)⟩,
    CV.up ia (CV.zero hF), fun y => ?_, fun y v => ?_, fun y v => ?_, fun y => ?_, P.z0, P.z1, fun w h h' => ?_, P.i0, P.i1, fun y f n n' => ?_⟩
  · rw [smul_dotProduct, up_dot]; simp [mul_inv_cancel₀ (a0 y).ne']
  · show T0 _ _ _ (x y (e v)) = _; rw [P.x0, T0_up, h1]; simp
  · show T0 _ _ _ (x y (e' v)) = up 1 (D' y v) + (up 1 0 ⬝ᵥ up 1 (D' y v)) • up (a y)⁻¹ 0; rw [P.x1, T0_up, h2, up_dot, up_smul, up_add]; simp [add_comm]
  · show Tb _ _ _ (l y f0) = a y • up 1 (-φ y); rw [P.l0, Tb_up, up_smul]; simp
  · obtain ⟨v, rfl⟩ := (P.z1 w).1 h'; exact P.dj v h
  · show 0 < Tb _ _ _ (l y f) ⬝ᵥ up (a y)⁻¹ 0; rw [← nn, tb]; exact m y f n n'

end PT4.Jp
