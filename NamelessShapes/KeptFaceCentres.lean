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

The centres of mass of a kept face

=== HAND PROOF
Let `c_Z` and `c` be the centres of mass of the vertices of `W(y)` in the face `Z` and of all vertices. Some affine function `f` is zero at the vertices in `Z` and positive at the other vertices, and there is another vertex, since `Z` is a proper face. So `f(c_Z) = 0 < f(c)`, and `c_Z ≠ c`.
Let `h y = y`. The isometry `ρ(h)` takes the vertex `a` of `W(y)` to the vertex `s(h) a` of `W(h y) = W(y)`. So it permutes all vertices and fixes `c`. If `s(h)` keeps `Z`, then `ρ(h)` permutes the vertices in `Z` and fixes `c_Z`. So it fixes `c_Z - c`. If `ρ(h) = -1`, then `c_Z - c = 0`, a contradiction.
`fixed_facet`. Let the isometry `r` of `ℝ^d`, `r 0 = 0`, permute the vertices `w_a` of a realization, and let it fix each vertex of the facet `Z`. For a coordinate `i` let `f(x) = (r x - x)_i`. This linear form is zero at the vertices in `Z`, so it is a multiple `c` of the affine form `y_Z` of the facet. Since `r` permutes the vertices, the sum of `f` over all vertices is `0`; the sum of `y_Z` is positive. So `c = 0`, and `f = 0`. This holds for all `i`, so `r = 1`.
`kept_facet_faithful`. If `h y = y`, then `ρ(h)` permutes the vertices of `W(y)` by `s(h)`. If it fixes each vertex of a facet, then `ρ(h) = 1`. So `s(h)` fixes all names, `s(h) = 1`, and `h = 1`.

=== FIDELITY
`centre w Z` is the centre of mass of the points `w_a`, `a` in the finite set `Z`. `P`, `s`, `Θ`, `W` are as in Theorem D (`IsEquivariant`), `y` is a point of `S`, `Z` is a non-empty proper face of `P` (a marked face is one). The vector from the centre of mass of the vertices of `W(y)` to that of the vertices of the face is not zero, each `ρ(h)` with `h y = y` and `s(h) Z = Z` fixes it, and `ρ(h) ≠ -1` for these `h`. This is the printed remark at the question on kept marked faces, for each face. `kept_facet_faithful` is its last sentence: if the face is a facet, only `1` fixes each vertex of it, among the `h` with `h y = y`; it is not necessary to assume that `h` keeps the face, since this follows.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `kept_face_centres` and `kept_facet_faithful` SAME as the text after Question 9.6. `fixed_facet` is a step.
-/

open Set Topology

namespace NamelessShapes.Reflections

open NamelessShapes.Challenge NamelessShapes.Solution

/-- the centre of mass of the points with names in `Z` -/
noncomputable def centre {V : Type} {d : ℕ} (w : V → Fin d → ℝ) (Z : Finset V) : EuclideanSpace ℝ (Fin d) := (Z.card : ℝ)⁻¹ • ∑ a ∈ Z, point (w a)

/-- **A kept face gives a fixed vector: the difference of the two centres of mass.** -/
theorem kept_face_centres {G : Type} [Group G] {d : ℕ} (ρ : G →* O d) {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} [Fintype V] (v : V → Fin d → ℝ)
    (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (H : IsEquivariant ρ v s Θ W) (y : S) (Z : Finset V) (hZ : IsFace v (Z : Set V)) (h0 : Z.Nonempty) (h1 : Z ≠ Finset.univ) :
    centre (W y).1 Z - centre (W y).1 Finset.univ ≠ 0 ∧
      ∀ h : G, h • y = y → (s h : Equiv.Perm V) '' (Z : Set V) = Z →
        ρ h (centre (W y).1 Z - centre (W y).1 Finset.univ) = centre (W y).1 Z - centre (W y).1 Finset.univ ∧ ¬ ∀ x, ρ h x = -x := by
  classical
  let x : V → EuclideanSpace ℝ (Fin d) := fun a => point ((W y).1 a)
  have D0 : (0 : ℝ) < Z.card := by exact_mod_cast Finset.card_pos.2 h0
  have N0 : (0 : ℝ) < Fintype.card V := by
    obtain ⟨a, -⟩ := h0
    have : Nonempty V := ⟨a⟩
    exact_mod_cast Fintype.card_pos
  have ne : centre (W y).1 Z - centre (W y).1 Finset.univ ≠ 0 := fun e => by
    have hZ' : PU6.IsFace (W y).1 (Z : Set V) := by
      have := ((W y).2.2 Z).1 hZ
      rw [show (Equiv.refl V) '' (Z : Set V) = Z from Set.image_id _] at this
      exact this
    obtain ⟨g, g0, gz⟩ := (PT4Fin.face_iff _ _).1 hZ'
    have mem : ∀ a, a ∈ Z ↔ g (1, (W y).1 a) = 0 := fun a => by
      have : a ∈ (Z : Set V) ↔ a ∈ {k | g (1, (W y).1 k) = 0} := by rw [gz]
      exact this
    let f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := g.comp ((LinearMap.inr ℝ ℝ (Fin d → ℝ)).comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap)
    have fx : ∀ a, g (1, (W y).1 a) = g (1, 0) + f (x a) := fun a => by
      show _ = g (1, 0) + g (0, (W y).1 a)
      rw [← map_add]; congr 1; simp
    have s1 : ∑ a ∈ Z, f (x a) = -(Z.card * g (1, 0)) := by
      have : ∑ a ∈ Z, g (1, (W y).1 a) = 0 := Finset.sum_eq_zero fun a ha => (mem a).1 ha
      simp only [fx, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at this
      linarith
    have s2 : 0 < Fintype.card V * g (1, 0) + ∑ a, f (x a) := by
      obtain ⟨b, hb⟩ : ∃ b, b ∉ Z := by by_contra q; push Not at q; exact h1 (Finset.eq_univ_of_forall q)
      have : 0 < ∑ a, g (1, (W y).1 a) := Finset.sum_pos' (fun a _ => g0 a) ⟨b, Finset.mem_univ _, lt_of_le_of_ne (g0 b) fun q => hb ((mem b).2 q.symm)⟩
      simp only [fx, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at this
      exact this
    have s3 : f ((Z.card : ℝ)⁻¹ • ∑ a ∈ Z, x a - ((Finset.univ : Finset V).card : ℝ)⁻¹ • ∑ a, x a) = 0 := by
      have e' : (Z.card : ℝ)⁻¹ • ∑ a ∈ Z, x a - ((Finset.univ : Finset V).card : ℝ)⁻¹ • ∑ a, x a = 0 := e
      rw [e', map_zero]
    simp only [map_sub, map_smul, map_sum, smul_eq_mul, s1, Finset.card_univ] at s3
    have s4 : (Fintype.card V : ℝ)⁻¹ * ∑ a, f (x a) = -g (1, 0) := by
      have : (Z.card : ℝ)⁻¹ * -(Z.card * g (1, 0)) = -g (1, 0) := by field_simp
      linarith
    have s5 : ∑ a, f (x a) = -(Fintype.card V * g (1, 0)) := by
      have := congrArg (fun t => (Fintype.card V : ℝ) * t) s4
      simp only [← mul_assoc, mul_inv_cancel₀ N0.ne', one_mul] at this
      linarith
    linarith
  refine ⟨ne, fun h hy hh => ?_⟩
  have fix : ρ h (centre (W y).1 Z - centre (W y).1 Finset.univ) = centre (W y).1 Z - centre (W y).1 Finset.univ := by
    have iso : ∀ a, ρ h (x a) = x ((s h : Equiv.Perm V) a) := fun a => by
      have := H.isometry h y a
      rwa [hy] at this
    have k : ∀ a, a ∈ Z ↔ (s h : Equiv.Perm V) a ∈ Z := fun a => by
      constructor
      · intro q
        have : (s h : Equiv.Perm V) a ∈ (s h : Equiv.Perm V) '' (Z : Set V) := ⟨a, q, rfl⟩
        rw [hh] at this; exact this
      · intro q
        have q' : (s h : Equiv.Perm V) a ∈ (Z : Set V) := q
        rw [← hh] at q'
        obtain ⟨b, hb, e⟩ := q'
        rwa [← (s h : Equiv.Perm V).injective e]
    show ρ h ((Z.card : ℝ)⁻¹ • ∑ a ∈ Z, x a - ((Finset.univ : Finset V).card : ℝ)⁻¹ • ∑ a, x a) = (Z.card : ℝ)⁻¹ • ∑ a ∈ Z, x a - ((Finset.univ : Finset V).card : ℝ)⁻¹ • ∑ a, x a
    rw [map_sub, map_smul, map_smul, map_sum, map_sum]
    simp only [iso]
    rw [Equiv.sum_comp (s h : Equiv.Perm V) x, Finset.sum_equiv (s h : Equiv.Perm V) (t := Z) (g := x) k fun _ _ => rfl]
  refine ⟨fix, fun q => ne ?_⟩
  rw [q] at fix
  have two : (2 : ℝ) • (centre (W y).1 Z - centre (W y).1 Finset.univ) = 0 := by
    rw [two_smul]; nth_rewrite 1 [← fix]; exact neg_add_cancel _
  exact (smul_eq_zero.1 two).resolve_left two_ne_zero

/-- an isometry that permutes the vertices of a realization and fixes each vertex of a facet is the identity -/
theorem fixed_facet {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) (w : Realization v) (Z : Set V) (hZ : IsFacet v Z) (r : O d) (τ : Equiv.Perm V)
    (hr : ∀ a, r (point (w.1 a)) = point (w.1 (τ a))) (hf : ∀ a ∈ Z, r (point (w.1 a)) = point (w.1 a)) : r = 1 := by
  classical
  cases nonempty_fintype V
  obtain ⟨y, C, hy⟩ := PT4.M4.cfg_of hv w
  let F : PT4.GConv.Fac v := ⟨Z, hZ⟩
  let f : Fin d → Module.Dual ℝ (ℝ × (Fin d → ℝ)) := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).toLinearMap ∘ₗ (r.toLinearEquiv.toLinearMap - LinearMap.id) ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap ∘ₗ LinearMap.snd ℝ ℝ (Fin d → ℝ)
  have fv : ∀ i t x, f i (t, x) = (r (point x) - point x) i := fun i t x => rfl
  have f0 : ∀ i, f i = 0 := fun i => by
    obtain ⟨c, hc⟩ := C.rk F (f i) fun a ha => by
      have h1 : f i (1, w.1 a) = 0 := by rw [fv, hf a ((hy a F).1 ha), sub_self]; rfl
      exact h1
    have s1 : ∑ a, f i (1, w.1 a) = 0 := by
      have e : ∀ a, f i (1, w.1 a) = w.1 (τ a) i - w.1 a i := fun a => by rw [fv, hr]; rfl
      simp only [e, Finset.sum_sub_distrib]
      rw [Equiv.sum_comp τ fun a => w.1 a i, sub_self]
    obtain ⟨b, hb⟩ : ∃ b, b ∉ Z := by by_contra q; push Not at q; exact hZ.2.1 (Set.eq_univ_of_forall q)
    have s2 : 0 < ∑ a, y F (1, w.1 a) := Finset.sum_pos' (fun a _ => C.nn a F) ⟨b, Finset.mem_univ _, lt_of_le_of_ne (C.nn b F) fun q => hb ((hy b F).1 q.symm)⟩
    have s3 : ∑ a, f i (1, w.1 a) = c * ∑ a, y F (1, w.1 a) := by rw [Finset.mul_sum, hc]; rfl
    rw [s1] at s3
    rw [hc, (mul_eq_zero.1 s3.symm).resolve_right s2.ne', zero_smul]
  refine LinearIsometryEquiv.ext fun x => PiLp.ext fun i => ?_
  have := fv i 0 x.ofLp
  rw [f0] at this
  exact (sub_eq_zero.1 this.symm : (r x) i = x i)

/-- **Only `1` fixes each vertex of a facet.** -/
theorem kept_facet_faithful {G : Type} [Group G] {d : ℕ} (ρ : G →* O d) {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} [Finite V] (v : V → Fin d → ℝ) (hv : IsPolytope v)
    (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (H : IsEquivariant ρ v s Θ W) (y : S) (Z : Set V) (hZ : IsFacet v Z) (h : G) (hy : h • y = y)
    (hf : ∀ a ∈ Z, ρ h (point ((W y).1 a)) = point ((W y).1 a)) : h = 1 := by
  have pi : Function.Injective (point (d := d)) := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.injective
  have iso : ∀ a, ρ h (point ((W y).1 a)) = point ((W y).1 ((s h : Equiv.Perm V) a)) := fun a => by
    have := H.isometry h y a
    rwa [hy] at this
  have r1 := fixed_facet hv (W y) Z hZ (ρ h) _ iso hf
  refine s.injective ((Subtype.ext (Equiv.ext fun a => ?_)).trans (map_one s).symm)
  refine (W y).2.1.2.injective (pi ?_)
  rw [← iso, r1]; rfl

end NamelessShapes.Reflections
