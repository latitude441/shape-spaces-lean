/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.ProjectiveStabilizer
public import NamelessShapes.ReflectionFreeGroups

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Hand proof and fidelity statement

One polytope for all subgroups, with a distinguished set of vertices

=== HAND PROOF
Take Theorem D with the set `J = G`, on which `G` acts by left multiplication, and one rational `(d-1)`-polytope at each place. Let `a` be a fixed vertex of the marked face `e_1`. Then `s(h) a` is the corresponding vertex of `e_h`. Different marked faces have no common vertex, so `s(g) a = s(h) a` only for `g = h`. Let `U_H = {s(h) a : h ∈ H}`. If `s(g) U_H = U_H`, then `s(g) a = s(h) a` for some `h` in `H`, so `g = h ∈ H`; the converse is clear. So the automorphisms that keep `U_H` are `s(H)`, and
`subgroup_quotient` gives the homeomorphism with `S/H`.

=== FIDELITY
The hypotheses are those of Theorem D without marked faces. `P`, `s`, `Θ`, `W` and the vertex `a` do not depend on `H`. For each subgroup `H`: `s(g)` maps the set `{s(h) a : h ∈ H}` onto itself if and only if `g ∈ H`; and the space of the classes with names, two being equivalent if an automorphism that keeps this set carries one to the other, is homeomorphic to `S/H`, by the map induced by `Θ`.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `distinguished_vertices` SAME.
-/


open Set Topology

namespace NamelessShapes.Reflections

open NamelessShapes.Challenge NamelessShapes.Solution

/-- **One polytope for all subgroups, with a distinguished set of vertices.** Under the hypotheses of Theorem D there is a polytope as in Theorem D (without marked faces) with a vertex `a` such that for each subgroup `H` of `G`
an automorphism `s(g)` keeps the set `{s(h) a : h ∈ H}` if and only if `g ∈ H`; and the classes with names modulo the automorphisms that keep this set form a space homeomorphic to `S/H`. -/
theorem distinguished_vertices (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (ρ : G →* O d) (hρ : Function.Injective ρ)
    (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S] (hS : IsBasic S) (hn : S.Nonempty) (hb : ActsByBasicMaps G S) (h11 : ∀ g, IsReflection (ρ g) → ∀ y : S, g • y ≠ y) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (a : V),
      N < Fintype.card V ∧ IsPolytope v ∧ IsEquivariant ρ v s Θ W ∧ ∀ H : Subgroup G,
        (∀ g : G, (s g : Equiv.Perm V) '' ((fun h : G => (s h : Equiv.Perm V) a) '' H) = (fun h : G => (s h : Equiv.Perm V) a) '' H ↔ g ∈ H) ∧
        ∃ Ψ : (Quot fun c c' : ShapeSpace v => ∃ σ : Aut v, (σ : Equiv.Perm V) '' ((fun h : G => (s h : Equiv.Perm V) a) '' H) = (fun h : G => (s h : Equiv.Perm V) a) '' H ∧
            ∃ w w' : Realization v, IsRenamed (σ : Equiv.Perm V) w w' ∧ c = cls w ∧ c' = cls w') ≃ₜ OrbitSpace H S, ∀ c, Ψ (Quot.mk _ c) = Quot.mk _ (Θ c) := by
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := ⟨d - 1, by omega⟩
  have ht : 2 ≤ t := by omega
  have B := block_polytope ht
  obtain ⟨V, fV, v, s, Θ, W, e, h1, h2, h3, h4, h5, -⟩ := theorem_D (t + 1) hd G ρ hρ ν S hS hn hb (fun _ => h11) G (fun h j q => mul_eq_right.1 q)
    (fun _ => BN t) (fun _ => t) (fun _ => block t) (fun _ => Nat.lt_succ_self t) (fun _ => B) (fun _ _ => ⟨block t, B, fun Z => by simp [Equiv.coe_refl, Set.image_id]⟩)
    (fun _ i a => by
      obtain ⟨c, hc⟩ := block_rational t i a
      refine ⟨MvPolynomial.C c, 1, fun y => ⟨by simp, ?_⟩⟩
      show block t i a = _
      rw [hc]; simp) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) N
  obtain ⟨i⟩ : Nonempty (BN t) := by
    by_contra q
    have := not_nonempty_iff.1 q
    have h1 : affineSpan ℝ (Set.range (block t)) = ⊤ := B.1
    rw [Set.range_eq_empty, AffineSubspace.span_empty] at h1
    exact absurd h1 bot_ne_top
  have orb : ∀ h : G, (s h : Equiv.Perm V) (e 1 i) = e h i := fun h => by
    have : e (h * 1) i = (s h : Equiv.Perm V) (e 1 i) := h5 h 1 i
    rw [← this, mul_one]
  have free : ∀ g h : G, (s g : Equiv.Perm V) (e 1 i) = (s h : Equiv.Perm V) (e 1 i) → g = h := fun g h q => by
    by_contra ne
    rw [orb, orb] at q
    exact Set.disjoint_left.1 (h4 g h ne) ⟨i, rfl⟩ ⟨i, q.symm⟩
  have mul : ∀ g h : G, (s g : Equiv.Perm V) ((s h : Equiv.Perm V) (e 1 i)) = (s (g * h) : Equiv.Perm V) (e 1 i) := fun g h => by rw [map_mul]; rfl
  refine ⟨V, fV, v, s, Θ, W, e 1 i, h1, h2, h3, fun H => ?_⟩
  have key : ∀ g : G, (s g : Equiv.Perm V) '' ((fun h : G => (s h : Equiv.Perm V) (e 1 i)) '' H) = (fun h : G => (s h : Equiv.Perm V) (e 1 i)) '' H ↔ g ∈ H := fun g => by
    constructor
    · intro q
      have : (s g : Equiv.Perm V) ((s 1 : Equiv.Perm V) (e 1 i)) ∈ (fun h : G => (s h : Equiv.Perm V) (e 1 i)) '' H := by
        rw [← q]; exact ⟨_, ⟨1, H.one_mem, rfl⟩, rfl⟩
      obtain ⟨h, hh, e1⟩ := this
      rw [mul, mul_one] at e1
      rw [← free _ _ e1]; exact hh
    · intro hg
      ext b; constructor
      · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
        exact ⟨g * h, H.mul_mem hg hh, (mul g h).symm⟩
      · rintro ⟨h, hh, rfl⟩
        exact ⟨_, ⟨g⁻¹ * h, H.mul_mem (H.inv_mem hg) hh, rfl⟩, by show (s g : Equiv.Perm V) ((s (g⁻¹ * h) : Equiv.Perm V) (e 1 i)) = _; rw [mul, mul_inv_cancel_left]⟩
  refine ⟨key, ?_⟩
  obtain ⟨Ψ, hΨ⟩ := subgroup_quotient s Θ h3.equivariant H
  have rel : (fun c c' : ShapeSpace v => ∃ σ : Aut v, (σ : Equiv.Perm V) '' ((fun h : G => (s h : Equiv.Perm V) (e 1 i)) '' H) = (fun h : G => (s h : Equiv.Perm V) (e 1 i)) '' H ∧
      ∃ w w' : Realization v, IsRenamed (σ : Equiv.Perm V) w w' ∧ c = cls w ∧ c' = cls w') = fun c c' : ShapeSpace v => ∃ h ∈ H, ∃ w w' : Realization v, IsRenamed (s h : Equiv.Perm V) w w' ∧ c = cls w ∧ c' = cls w' := by
    funext c c'
    refine propext ⟨?_, ?_⟩
    · rintro ⟨σ, q, w⟩
      obtain ⟨g, rfl⟩ := s.surjective σ
      exact ⟨g, (key g).1 q, w⟩
    · rintro ⟨g, hg, w⟩; exact ⟨s g, (key g).2 hg, w⟩
  rw [rel]
  exact ⟨Ψ, hΨ⟩

end NamelessShapes.Reflections
