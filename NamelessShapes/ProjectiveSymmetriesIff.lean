/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.ProjectiveStabilizer

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Hand proof and fidelity statement

The projective symmetries of `W(y)`, in both directions

=== HAND PROOF
A projective map is given by an invertible linear map `g` of `ℝ × ℝ^d`; it takes `x` to `g(1,x)_2 / g(1,x)_1`, and it is defined on the polytope `W(y)` if `g(1,x)_1 ≠ 0` for all `x` in the polytope.
Let `h y = y`, and let `g` be a multiple of `(t, x) ↦ (t, ρ(h) x)`. The map is `ρ(h)`, and by Theorem D (ii) it takes the vertex `a` of `W(y)` to the vertex `s(h) a` of `W(h y) = W(y)`. So it permutes the vertices.
Conversely let the map take the set of the vertices onto itself. The function `g(1,x)_1` is affine and has no zero on the convex polytope, so it has one sign there. We replace `g` by `-g` if the sign is negative. The map is injective on the points where it is defined, since `g` is injective; so it gives a permutation `σ` of the names, with positive factors. By `projective_symmetries` (`σ = s(h)`, it fixes the class of `W(y)`, so `h y = y`; the composition with `ρ(h)⁻¹` fixes each named vertex, so it is the identity) `g` is a multiple of `(t, x) ↦ (t, ρ(h) x)`.

=== FIDELITY
`projMap g` is the projective map of `g`. The hypothesis on `g` says that the map is defined on all of the polytope `W(y)`, the convex hull of its vertices. `P`, `s`, `Θ`, `W` are as in Theorem D (`IsEquivariant`), with the clause (iv) (`NamesDetermine`) that `theorem_D_names` and `theorem_D_basic_marks` give. The conclusion is the printed equivalence: the map takes the set of the vertices of `W(y)` onto itself if and only if it is an element `h` of `G` with `h y = y`. "It is `h`" is stated for the linear map: `g` is a non-zero multiple of `(t, x) ↦ (t, ρ(h) x)`; so `projMap g x = ρ(h) x` for every `x`, which the second theorem states.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `projective_symmetries_iff` SAME as Corollary 1.2. `projMap_eq` SAME as the words "it is an element g": a multiple of the linear map of g gives the projective map g.
-/

open Module Set

namespace NamelessShapes.Reflections

open NamelessShapes.Challenge NamelessShapes.Solution

variable {d : ℕ}

/-- the projective map of the linear map `g`; the value has a meaning if the first coordinate of `g (1, x)` is not `0` -/
noncomputable def projMap (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (x : Fin d → ℝ) : Fin d → ℝ := (g (1, x)).1⁻¹ • (g (1, x)).2

/-- if `g` is a multiple of `(t, x) ↦ (t, r x)`, its projective map is `r` -/
theorem projMap_eq {g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))} {r : O d} {c : ℝ} (c0 : c ≠ 0) (h : ∀ (t : ℝ) (x : Fin d → ℝ), g (t, x) = c • (t, coordMap r x)) (x : Fin d → ℝ) :
    projMap g x = coordMap r x := by
  have : (c * 1)⁻¹ • c • coordMap r x = coordMap r x := by rw [mul_one, smul_smul, inv_mul_cancel₀ c0, one_smul]
  rw [projMap, h]; exact this

/-- **The projective symmetries of `W(y)`, whole statement.** A projective map that is defined on the polytope `W(y)` takes the set of its vertices onto itself if and only if it is an element `h` of `G` with `h y = y`. -/
theorem projective_symmetries_iff {G : Type} [Group G] (ρ : G →* O d) {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} [Finite V] (v : V → Fin d → ℝ)
    (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (H : IsEquivariant ρ v s Θ W) (D : NamesDetermine v) (y : S)
    (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (hg : ∀ x ∈ convexHull ℝ (Set.range (W y).1), (g (1, x)).1 ≠ 0) :
    projMap g '' Set.range (W y).1 = Set.range (W y).1 ↔ ∃ h : G, h • y = y ∧ ∃ c : ℝ, c ≠ 0 ∧ ∀ (t : ℝ) (x : Fin d → ℝ), g (t, x) = c • (t, coordMap (ρ h) x) := by
  have pi : Function.Injective (point (d := d)) := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.injective
  constructor
  · intro E
    have hv : ∀ a, (g (1, (W y).1 a)).1 ≠ 0 := fun a => hg _ (subset_convexHull ℝ _ ⟨a, rfl⟩)
    obtain ⟨a0⟩ : Nonempty V := by
      by_contra q
      have := not_nonempty_iff.1 q
      have h1 := (W y).2.1.1
      rw [Set.range_eq_empty, AffineSubspace.span_empty] at h1
      exact absurd h1 bot_ne_top
    -- one sign
    have sg : ∀ a, 0 < (g (1, (W y).1 a0)).1 * (g (1, (W y).1 a)).1 := fun a => by
      by_contra q
      have q : (g (1, (W y).1 a0)).1 * (g (1, (W y).1 a)).1 < 0 := lt_of_le_of_ne (not_lt.1 q) (mul_ne_zero (hv _) (hv _))
      set p := (g (1, (W y).1 a0)).1 with hp
      set p' := (g (1, (W y).1 a)).1 with hp'
      have ne : p - p' ≠ 0 := fun e => by
        rw [sub_eq_zero.1 e] at q; exact absurd (mul_self_nonneg p') (not_le.2 q)
      have t0 : 0 ≤ p / (p - p') := by
        rw [show p / (p - p') = (p * (p - p')) / (p - p') ^ 2 by field_simp]
        exact div_nonneg (by nlinarith [mul_self_nonneg p]) (sq_nonneg _)
      have t1 : 0 ≤ -p' / (p - p') := by
        rw [show -p' / (p - p') = (-p' * (p - p')) / (p - p') ^ 2 by field_simp]
        exact div_nonneg (by nlinarith [mul_self_nonneg p']) (sq_nonneg _)
      have ts : -p' / (p - p') + p / (p - p') = 1 := by field_simp; ring
      refine hg ((-p' / (p - p')) • (W y).1 a0 + (p / (p - p')) • (W y).1 a) (convex_convexHull ℝ (Set.range (W y).1) (subset_convexHull ℝ (Set.range (W y).1) ⟨a0, rfl⟩) (subset_convexHull ℝ (Set.range (W y).1) ⟨a, rfl⟩) t1 t0 ts) ?_
      have e : ((1, (-p' / (p - p')) • (W y).1 a0 + (p / (p - p')) • (W y).1 a) : ℝ × (Fin d → ℝ)) = (-p' / (p - p')) • (1, (W y).1 a0) + (p / (p - p')) • (1, (W y).1 a) :=
        Prod.ext (by simp [ts]) (by simp)
      rw [e, map_add, map_smul, map_smul, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, ← hp, ← hp', smul_eq_mul, smul_eq_mul]
      field_simp; ring
    -- the permutation
    have im : ∀ a, ∃ b, projMap g ((W y).1 a) = (W y).1 b := fun a => by
      have : projMap g ((W y).1 a) ∈ Set.range (W y).1 := by rw [← E]; exact ⟨_, ⟨a, rfl⟩, rfl⟩
      obtain ⟨b, hb⟩ := this
      exact ⟨b, hb.symm⟩
    choose τ hτ using im
    have gv : ∀ a, g (1, (W y).1 a) = (g (1, (W y).1 a)).1 • (1, (W y).1 (τ a)) := fun a => by
      rw [← hτ]
      refine Prod.ext (by simp) ?_
      show _ = (g (1, (W y).1 a)).1 • (g (1, (W y).1 a)).1⁻¹ • (g (1, (W y).1 a)).2
      rw [smul_smul, mul_inv_cancel₀ (hv a), one_smul]
    have inj : Function.Injective τ := fun a b e => by
      have h1 := gv a
      have h2 := gv b
      rw [← e] at h2
      have h3 : g ((g (1, (W y).1 b)).1 • (1, (W y).1 a)) = g ((g (1, (W y).1 a)).1 • (1, (W y).1 b)) := by
        rw [map_smul, map_smul]; conv_lhs => rw [h1]
        conv_rhs => rw [h2]
        rw [smul_comm]
      have h4 := g.injective h3
      have h5 := congrArg Prod.fst h4
      simp only [Prod.smul_fst, smul_eq_mul, mul_one] at h5
      have h6 := congrArg Prod.snd h4
      simp only [Prod.smul_snd, h5] at h6
      exact (W y).2.1.2.injective (smul_right_injective _ (hv a) h6)
    let σ : Equiv.Perm V := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 inj)
    -- the positive multiple
    let ε := (g (1, (W y).1 a0)).1
    have ε0 : ε ≠ 0 := hv a0
    obtain ⟨h, c, c0, hy, -, hc⟩ := projective_symmetries ρ v s Θ W H D y (g.trans (LinearEquiv.smulOfNeZero ℝ _ ε ε0)) σ (fun a => ε * (g (1, (W y).1 a)).1) fun a => ⟨sg a, by
      show ε • g (1, (W y).1 a) = _
      conv_lhs => rw [gv a]
      rw [smul_smul]; rfl⟩
    refine ⟨h, hy, ε⁻¹ * c, mul_ne_zero (inv_ne_zero ε0) c0.ne', fun t x => ?_⟩
    have : ε • g (t, x) = c • (t, coordMap (ρ h) x) := hc t x
    rw [mul_smul, ← this, smul_smul, inv_mul_cancel₀ ε0, one_smul]
  · rintro ⟨h, hy, c, c0, hc⟩
    have iso : ∀ a, projMap g ((W y).1 a) = (W y).1 ((s h : Equiv.Perm V) a) := fun a => by
      rw [projMap_eq c0 hc]
      exact pi (by rw [coordMap_point, H.isometry h y a, hy])
    ext z
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨_, (iso a).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨(s h : Equiv.Perm V).symm a, rfl⟩, by rw [iso, Equiv.apply_symm_apply]⟩

end NamelessShapes.Reflections
