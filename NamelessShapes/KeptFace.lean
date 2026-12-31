/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.ReflectionsCompact

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Hand proof and fidelity statement

A kept face gives a fixed vector

=== HAND PROOF
Let `c_Z` and `c` be the means of the vertices of `W(y)` in the face `Z` and of all vertices. A form that is zero on the face and positive at the other vertices is zero at `c_Z` and positive at `c`; so `z = c_Z - c ≠ 0`. If `h y = y`, then `ρ(h)` permutes the vertices of `W(y)` by `s(h)`; if `s(h)` keeps `Z`, then `ρ(h)` fixes `c_Z` and `c`, so it fixes `z`.

=== FIDELITY
`P`, `s`, `Θ`, `W` are as in Theorem D (`IsEquivariant`), `y` a point of `S`, `Z` a non-empty proper face of `P`. There is one vector `z ≠ 0` with `ρ(h) z = z` for all `h` with `h y = y` and `s(h) Z = Z`. So `ρ(h) = -1` is excluded for such `h`.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `kept_face` WEAKER: missing: WHICH vector is fixed (from the centre of mass of the vertices of `W(y)` to that of the vertices of the face); the theorem gives some fixed vector that is not zero.
-/


open Set Topology

namespace NamelessShapes.Reflections

open NamelessShapes.Challenge NamelessShapes.Solution

/-- **A kept face gives a fixed vector.** Let `P`, `s`, `W` be as in Theorem D, let `y` be a point of `S` and let `Z` be a non-empty proper face of `P`. There is a vector `z ≠ 0` that is fixed by each `ρ(h)`
for which `h y = y` and `s(h)` keeps `Z`. -/
theorem kept_face {G : Type} [Group G] {d : ℕ} (ρ : G →* O d) {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} [Finite V] (v : V → Fin d → ℝ)
    (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (H : IsEquivariant ρ v s Θ W) (y : S) (Z : Set V) (hZ : IsFace v Z) (h0 : Z.Nonempty) (h1 : Z ≠ Set.univ) :
    ∃ z : EuclideanSpace ℝ (Fin d), z ≠ 0 ∧ ∀ h : G, h • y = y → (s h : Equiv.Perm V) '' Z = Z → ρ h z = z := by
  classical
  cases nonempty_fintype V
  let x : V → EuclideanSpace ℝ (Fin d) := fun a => point ((W y).1 a)
  let D : Finset V := Finset.univ.filter (· ∈ Z)
  have memD : ∀ a, a ∈ D ↔ a ∈ Z := fun a => by simp [D]
  have D0 : (0 : ℝ) < D.card := by
    obtain ⟨a, ha⟩ := h0
    exact_mod_cast Finset.card_pos.2 ⟨a, (memD a).2 ha⟩
  have N0 : (0 : ℝ) < Fintype.card V := by
    obtain ⟨a, -⟩ := h0
    have : Nonempty V := ⟨a⟩
    exact_mod_cast Fintype.card_pos
  let z : EuclideanSpace ℝ (Fin d) := (D.card : ℝ)⁻¹ • ∑ a ∈ D, x a - (Fintype.card V : ℝ)⁻¹ • ∑ a, x a
  refine ⟨z, fun e => ?_, fun h hy hh => ?_⟩
  · -- a form of the face
    have hZ' : PU6.IsFace (W y).1 Z := by
      have := ((W y).2.2 Z).1 hZ
      rw [show (Equiv.refl V) '' Z = Z from Set.image_id _] at this
      exact this
    obtain ⟨g, g0, gz⟩ := (PT4Fin.face_iff _ _).1 hZ'
    have mem : ∀ a, a ∈ Z ↔ g (1, (W y).1 a) = 0 := fun a => by
      have : a ∈ Z ↔ a ∈ {k | g (1, (W y).1 k) = 0} := by rw [gz]
      exact this
    let f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := g.comp ((LinearMap.inr ℝ ℝ (Fin d → ℝ)).comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap)
    have fx : ∀ a, g (1, (W y).1 a) = g (1, 0) + f (x a) := fun a => by
      show _ = g (1, 0) + g (0, (W y).1 a)
      rw [← map_add]; congr 1; simp
    have s1 : ∑ a ∈ D, f (x a) = -(D.card * g (1, 0)) := by
      have : ∑ a ∈ D, g (1, (W y).1 a) = 0 := Finset.sum_eq_zero fun a ha => (mem a).1 ((memD a).1 ha)
      simp only [fx, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at this
      linarith
    have s2 : 0 < Fintype.card V * g (1, 0) + ∑ a, f (x a) := by
      obtain ⟨b, hb⟩ : ∃ b, b ∉ Z := by by_contra q; push Not at q; exact h1 (Set.eq_univ_of_forall q)
      have : 0 < ∑ a, g (1, (W y).1 a) := Finset.sum_pos' (fun a _ => g0 a) ⟨b, Finset.mem_univ _, lt_of_le_of_ne (g0 b) fun q => hb ((mem b).2 q.symm)⟩
      simp only [fx, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at this
      exact this
    have s3 : f z = 0 := by rw [e, map_zero]
    simp only [z, map_sub, map_smul, map_sum, smul_eq_mul, s1] at s3
    have s4 : (Fintype.card V : ℝ)⁻¹ * ∑ a, f (x a) = -g (1, 0) := by
      have : (D.card : ℝ)⁻¹ * -(D.card * g (1, 0)) = -g (1, 0) := by field_simp
      linarith
    have s5 : ∑ a, f (x a) = -(Fintype.card V * g (1, 0)) := by
      have := congrArg (fun t => (Fintype.card V : ℝ) * t) s4
      simp only [← mul_assoc, mul_inv_cancel₀ N0.ne', one_mul] at this
      linarith
    linarith
  · have iso : ∀ a, ρ h (x a) = x ((s h : Equiv.Perm V) a) := fun a => by
      have := H.isometry h y a
      rwa [hy] at this
    have k : ∀ a, (s h : Equiv.Perm V) a ∈ Z ↔ a ∈ Z := fun a => by
      constructor
      · intro q
        rw [← hh] at q
        obtain ⟨b, hb, e⟩ := q
        rwa [← (s h : Equiv.Perm V).injective e]
      · intro q; rw [← hh]; exact ⟨a, q, rfl⟩
    show ρ h ((D.card : ℝ)⁻¹ • ∑ a ∈ D, x a - (Fintype.card V : ℝ)⁻¹ • ∑ a, x a) = _
    rw [map_sub, map_smul, map_smul, map_sum, map_sum]
    simp only [iso]
    rw [Equiv.sum_comp (s h : Equiv.Perm V) x, Finset.sum_equiv (s h : Equiv.Perm V) (t := D) (g := x) (fun a => by rw [memD, memD, k]) fun _ _ => rfl]

end NamelessShapes.Reflections
