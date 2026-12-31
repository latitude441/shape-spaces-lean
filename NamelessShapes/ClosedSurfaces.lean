/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.DimensionFour

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

After Theorem A: every closed surface is the shape space without names of a 4-polytope

=== HAND PROOF
Printed (after Theorem A): "In particular every non-empty finite graph is, up to homeomorphism, the shape space without names of a 4-polytope. The same holds for every closed surface, because closed surfaces can be triangulated by a theorem of Radó."

Let X be a closed surface. By the triangulation theorem for surfaces there are a finite complex K of dimension at most 2 and a homeomorphism from X to |K|. X is not empty, so |K| is not |L| for the empty subcomplex L. The dimension of K is at most 3. So by the sentence before (`dimension_four_complex`) there is for each N a 4-polytope with more than N vertices whose shape space without names is homeomorphic to |K|, and so to X.

=== THE CITED THEOREM
The triangulation theorem for surfaces is the hypothesis `rado` : each compact 2-dimensional manifold is homeomorphic to |K| for a finite complex K of dimension at most 2. It is not in Mathlib, and it is not proved here. Sources:
T. Radó, Über den Begriff der Riemannschen Fläche, Acta Sci. Math. (Szeged) 2 (1925), 101-121 (the first proof; not read here).
A. Hatcher, The Kirby torus trick for surfaces, arXiv:1312.3518v3, Section 1, Theorem A: "Every topological surface has a smooth structure", with "surface" = a 2-dimensional manifold, Hausdorff and with countably many charts, possibly with boundary; the introduction says "in particular that surfaces can be triangulated", and names Radó 1925 as the first proof (read: the abstract, the introduction and the statements in Section 1; a smooth structure gives a smooth triangulation, and a triangulation of a compact space is finite).

=== FIDELITY
A closed surface is a compact Hausdorff space, not empty, in which each point has an open neighbourhood that is homeomorphic to the plane. It need not be connected; the print does not say if it has to be. "Up to homeomorphism": the shape space without names is homeomorphic to X. The number N is not in the printed sentence. The hypothesis `rado` is the theorem of Radó for compact surfaces and nothing more; the theorem holds under this hypothesis only.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `closed_surface` WEAKER than the printed sentence, for one reason: that closed surfaces can be triangulated is the hypothesis `rado`, a published theorem. The conclusion is at least the printed one. Finite graphs are not in this theorem; they are the case n = 1, L empty, d = 4 of part (ii) of Theorem A (`theorem_A_full`).
-/

open Set Topology

namespace NamelessShapes.Remarks

open NamelessShapes.Challenge

/-- A closed surface: a compact Hausdorff space, not empty, in which each point has an open neighbourhood homeomorphic to the plane. -/
structure IsClosedSurface (X : Type) [TopologicalSpace X] : Prop where
  nonempty : Nonempty X
  hausdorff : T2Space X
  compact : CompactSpace X
  plane : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin 2))

/-- The triangulation theorem for closed surfaces (Radó 1925): a closed surface is homeomorphic to `|K|` for a finite complex `K` of dimension at most `2`. This is the statement only. -/
def SurfacesAreTriangulable : Prop :=
  ∀ (X : Type) [TopologicalSpace X], IsClosedSurface X → ∃ (ι : Type) (_ : Fintype ι) (K : Set (Finset ι)), IsComplex K ∧ (∀ F ∈ K, F.card ≤ 2 + 1) ∧ Nonempty (X ≃ₜ space K)

/-- **After Theorem A.** If closed surfaces are triangulable (the theorem of Radó), then every closed surface is homeomorphic to the shape space without names of a `4`-polytope with more than `N` vertices, for each `N`. -/
theorem closed_surface (rado : SurfacesAreTriangulable) (X : Type) [TopologicalSpace X] (hX : IsClosedSurface X) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ X) := by
  obtain ⟨ι, _, K, hK, h2, ⟨H⟩⟩ := rado X hX
  have e : space (∅ : Set (Finset ι)) = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨-, -, F, hF, -⟩ := hx; exact hF
  obtain ⟨x⟩ := hX.nonempty
  have ne : space K ≠ space (∅ : Set (Finset ι)) := fun h => by
    have k : (H x : ι → ℝ) ∈ space (∅ : Set (Finset ι)) := h ▸ (H x).2
    rw [e] at k; exact k
  obtain ⟨V, fV, v, a, b, ⟨T⟩⟩ := dimension_four_complex K ∅ hK (fun F hF => absurd hF (Set.notMem_empty F)) (Set.empty_subset _) ne (fun F hF => (h2 F hF).trans (by omega)) N
  exact ⟨V, fV, v, a, b, ⟨(T.trans (Homeomorph.setCongr (by rw [e, Set.sdiff_empty]))).trans H.symm⟩⟩

end NamelessShapes.Remarks
