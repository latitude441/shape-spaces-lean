/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MirrorCompactAnyDim.Necessary
public import Library.MirrorEverySpace.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the last part of Theorem E. Written from the Lean proof.

The map x -> x - 2 (b + a.x) n with a.n = 1 is an affine map. It is an involution, not the identity, and it fixes the points of the hyperplane b + a.x = 0. So the theorem on affine reflections applies.

=== STATEMENTS
* compact_forces : Let v be a d-polytope, d any number, w a realization of v and T an affine reflection of R^d, perhaps oblique, that takes each vertex of w to a vertex of w, and let the connected component of the class of w in the space of the classes with names be compact. Then there is an automorphism s of the face lattice of v with T(w_i) = w_(s(i)) for all names i, such that v has a facet A for which s(A) is another facet and A and s(A) contain together all vertices, or v has a vertex a with s(a) not a such that each facet of v contains a or s(a).
-/

/-! # Mirror compact any dim

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.MrcE

open PT4.G PT4.Syd

open PU6 (IsPolytope IsCombIso)

/-- an affine reflection of R^d, perhaps oblique: T x = x - 2 (b + a.x) n with a.n = 1 -/
def AffRefl {d : ℕ} (T : (Fin d → ℝ) → Fin d → ℝ) : Prop :=
  ∃ (b : ℝ) (a n : Fin d → ℝ), ∑ k, a k * n k = 1 ∧ ∀ x, T x = x - (2 * (b + ∑ k, a k * x k)) • n

/-- (i) two facets A and s A that contain together all vertices, or (ii) two vertices a and s a such that each facet contains one of them -/
def TwoEnds {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (s : Equiv.Perm V) : Prop :=
  (∃ A, PT4Fin.IsFacet v A ∧ PT4Fin.IsFacet v (s '' A) ∧ s '' A ≠ A ∧ A ∪ s '' A = Set.univ) ∨ ∃ a, s a ≠ a ∧ ∀ Z, PT4Fin.IsFacet v Z → a ∈ Z ∨ s a ∈ Z

/-- (1) EVERY DIMENSION: a mirror of a realization whose class lies in a compact component gives an automorphism with (i) or (ii) -/
def CompactForces : Prop := ∀ (d : ℕ) (V : Type) [Fintype V] (v : V → Fin d → ℝ), IsPolytope v → ∀ (w : PT4.G.Real v) (T : (Fin d → ℝ) → Fin d → ℝ), AffRefl T → (∀ i, ∃ j, T (w.1 i) = w.1 j) →
    IsCompact (connectedComponent (cl w)) → ∃ s : Equiv.Perm V, IsCombIso v v s ∧ (∀ i, w.1 (s i) = T (w.1 i)) ∧ TwoEnds v s

theorem compact_forces : CompactForces := by
  intro d V _ v hv w T hT hs hK
  obtain ⟨b, a, n, h1, h2⟩ := hT
  let f : Dual ℝ (PT4Fin.Eh d) := b • LinearMap.fst ℝ ℝ (Fin d → ℝ) + (∑ k, a k • LinearMap.proj k) ∘ₗ LinearMap.snd ℝ ℝ (Fin d → ℝ)
  have fv : ∀ c x, f (c, x) = b * c + ∑ k, a k * x k := fun c x => by
    show b * c + (∑ k, a k • (LinearMap.proj k : (Fin d → ℝ) →ₗ[ℝ] ℝ)) x = _
    simp
  let T' : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) := AffineMap.id ℝ _ - (2 : ℝ) • ((f ∘ₗ LinearMap.inr ℝ ℝ (Fin d → ℝ)).smulRight n).toAffineMap - AffineMap.const ℝ _ ((2 * b) • n)
  have e : ∀ x, T' x = T x := fun x => by
    rw [h2]
    show x - (2 : ℝ) • (f (0, x) • n) - (2 * b) • n = _
    rw [fv]; module
  have hR : PT4.MirC.IsRefl T' f := (PT4.MirC.reflection_iff _ _).2 ⟨n, by rw [fv, h1]; ring, fun x => by rw [e, h2, fv, mul_one]⟩
  obtain ⟨s, s1, s2, s3⟩ := theorem_C hv (w := w) hR (fun i => by rw [e]; exact hs i) hK
  exact ⟨s, s1, fun i => (s2 i).trans (e _), s3⟩

end PT4.MrcE
