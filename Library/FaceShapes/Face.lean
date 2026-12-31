/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FaceShapes.Unglue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

B < H < everything are faces of the glued polytope, so B has rank at most d - 1 and Φ rank at most d).

=== STATEMENTS
* Pj : A marked list of vertices is called a flat facet here if it is a facet that is a pyramid: all its vertices but one are the vertices of a face. Lemmas on marked faces and their shapes (`Pj` = projectively equal, name by name). If a polytope z has all faces of v that do not contain a flat facet of v, then each realization of z, restricted to the vertices of v, is a realization of v (`restrict`). A pyramid with several apexes is given up to projective maps by the shape of its base.
-/

/-! # Face shapes: face

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.GConv

namespace PT4.Fd

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4.G

open PT4Fin (Eh hom IsFacet)

/-- x is a projective copy of G, in a space of any dimension -/
def Pj {I : Type} {r d : ℕ} (G : I → Fin r → ℝ) (x : I → Fin d → ℝ) : Prop :=
  ∃ (φ : (ℝ × (Fin r → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ))) (c : I → ℝ), Function.Injective φ ∧ ∀ i, 0 < c i ∧ φ (1, G i) = c i • ((1, x i) : ℝ × (Fin d → ℝ))

section

variable {I J V : Type} {r s d : ℕ}

theorem Pj.trans {G : I → Fin r → ℝ} {H : I → Fin s → ℝ} {x : I → Fin d → ℝ} (h : Pj G H) (h' : Pj H x) : Pj G x := by
  obtain ⟨φ, c, i1, e1⟩ := h
  obtain ⟨φ', c', i1', e1'⟩ := h'
  exact ⟨φ' ∘ₗ φ, fun i => c i * c' i, i1'.comp i1, fun i => ⟨mul_pos (e1 i).1 (e1' i).1, by rw [LinearMap.comp_apply, (e1 i).2, map_smul, (e1' i).2, smul_smul]⟩⟩

theorem Pj.comp {G : I → Fin r → ℝ} {x : I → Fin d → ℝ} (h : Pj G x) (β : J → I) : Pj (fun b => G (β b)) fun b => x (β b) := by
  obtain ⟨φ, c, i1, e1⟩ := h
  exact ⟨φ, fun b => c (β b), i1, fun b => e1 _⟩

theorem FaceAs.trans [Finite V] {F : I → Fin r → ℝ} {G : J → Fin s → ℝ} {w : V → Fin d → ℝ} {ε : I → J} {e : J → V} (h : FaceAs F G ε) (h' : FaceAs G w e) :
    FaceAs F w fun i => e (ε i) :=
  ⟨h'.1.comp h.1, by
    have := (face_of_face h' (Set.range ε)).1 h.2.1
    rwa [← Set.range_comp] at this, Pj.trans h.2.2 (Pj.comp h'.2.2 ε)⟩

end

end PT4.Fd
