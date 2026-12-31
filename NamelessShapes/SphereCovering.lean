/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.ReflectionFreeGroups

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Hand proof and fidelity statement

Free actions give coverings; spheres and projective spaces

=== HAND PROOF
`free_covering`. Let the finite group `G` act on the locally compact Hausdorff space `S` by homeomorphisms such that only `1` has a fixed point. Each point `y` has a neighbourhood `U` whose translates `g U` are pairwise disjoint; so `S → S/G` is a covering, and each fibre is an orbit with `|G|` elements. If `Θ : M(P) → S` and `Θ₀ : M_0(P) → S/G` are homeomorphisms with `Θ₀[w] = G Θ[w]`, then the map `M(P) → M_0(P)` that forgets the names is the composition of `Θ`, the covering and `Θ₀⁻¹`; so it is a covering with `|G|` sheets.
`sphere_double_covering`. The group `{1,-1}` acts on `S^n ⊂ ℝ^(n+1)` by `x ↦ ±x`, a polynomial map, and `-x = x` has no solution on the sphere. The group has `2 < 4 ≤ d` elements, so Theorem C gives `P`, `s`, `Θ`, `Θ₀`, and `free_covering` applies. The automorphism that is not `1` acts by `x ↦ -x`. If it were a projective symmetry of a realization `w`, it would fix the class of `w`, a contradiction.

=== FIDELITY
For each `n ≥ 0`, `d ≥ 4` and `N` there is a `d`-polytope `P` with more than `N` vertices, with exactly two automorphisms, with homeomorphisms `Θ` from `M(P)` to the unit sphere `S^n` of the Euclidean space `ℝ^(n+1)` and `Θ₀` from `M_0(P)` to `S^n` modulo `x ∼ -x`, the real projective space of dimension `n` (a point for `n = 0`), such that `Θ₀` is induced by `Θ`, the automorphism `σ ≠ 1` becomes `x ↦ -x`, no class with names is symmetric (no automorphism `σ ≠ 1` is a projective map of a realization to itself), and the map `M(P) → M_0(P)` that forgets the names is a covering map each of whose fibres has exactly two points. The printed example is the case `d = 4`.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `sphere_double_covering` SAME as Example 6.5, for each `d ≥ 4`. `free_covering` STRONGER than the last sentence: it is for each free action of a finite group on a locally compact Hausdorff space.
-/

open Set Topology

namespace NamelessShapes.Reflections

open NamelessShapes.Challenge NamelessShapes.Solution

/-- **Free actions.** If `Θ` and `Θ₀` are as in Theorem C and only `1` has a fixed point in `S`, then forgetting the names is a covering with `|G|` sheets. -/
theorem free_covering {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {G : Type} [Group G] [Finite G] {S : Type} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] [MulAction G S]
    (cs : ∀ g : G, Continuous fun y : S => g • y) (free : ∀ (g : G) (y : S), g • y = y → g = 1) (Θ : ShapeSpace v ≃ₜ S) (Θ₀ : ShapeSpace₀ v ≃ₜ OrbitSpace G S)
    (h : ∀ w : Realization v, Θ₀ (cls₀ w) = Quot.mk _ (Θ (cls w))) :
    ∃ p : ShapeSpace v → ShapeSpace₀ v, (∀ w, p (cls w) = cls₀ w) ∧ IsCoveringMap p ∧ ∀ c, Nat.card (p ⁻¹' {c}) = Nat.card G := by
  have : ContinuousConstSMul G S := ⟨cs⟩
  have : IsCancelSMul G S := isCancelSMul_iff_eq_one_of_smul_eq.2 free
  have er : Equivalence fun y y' : S => ∃ g : G, g • y = y' :=
    ⟨fun y => ⟨1, one_smul _ _⟩, by rintro y _ ⟨g, rfl⟩; exact ⟨g⁻¹, inv_smul_smul _ _⟩, by rintro y _ _ ⟨g, rfl⟩ ⟨g', rfl⟩; exact ⟨g' * g, mul_smul _ _ _⟩⟩
  let q : S → OrbitSpace G S := Quot.mk _
  have qe : ∀ {y y' : S}, q y = q y' ↔ y ∈ MulAction.orbit G y' := fun {y y'} => by
    rw [eq_comm, er.quot_mk_eq_iff]; rfl
  have C : IsQuotientCoveringMap q G := isQuotientMap_quot_mk.isQuotientCoveringMap_of_properlyDiscontinuousSMul qe
  let p : ShapeSpace v → ShapeSpace₀ v := Θ₀.symm ∘ (q ∘ Θ)
  have pc : ∀ w, p (cls w) = cls₀ w := fun w => by
    show Θ₀.symm (Quot.mk _ (Θ (cls w))) = _
    rw [← h, Θ₀.symm_apply_apply]
  refine ⟨p, pc, (C.isCoveringMap.comp_homeomorph Θ).homeomorph_comp Θ₀.symm, fun c => ?_⟩
  obtain ⟨y, hy⟩ := Quot.exists_rep (Θ₀ c)
  have mem : ∀ x, x ∈ p ⁻¹' {c} ↔ ∃ g : G, g • y = Θ x := fun x => by
    show Θ₀.symm (q (Θ x)) = c ↔ _
    rw [Homeomorph.symm_apply_eq, ← hy]
    exact qe
  refine (Nat.card_congr (Equiv.ofBijective (fun g : G => (⟨Θ.symm (g • y), (mem _).2 ⟨g, by rw [Θ.apply_symm_apply]⟩⟩ : p ⁻¹' {c})) ⟨fun g g' e => ?_, fun x => ?_⟩)).symm
  · have e1 : g • y = g' • y := Θ.symm.injective (congrArg Subtype.val e)
    have := free (g'⁻¹ * g) y (by rw [mul_smul, e1, inv_smul_smul])
    exact (inv_mul_eq_one.1 this).symm
  · obtain ⟨g, hg⟩ := (mem x.1).1 x.2
    exact ⟨g, Subtype.ext (by show Θ.symm (g • y) = x.1; rw [hg, Θ.symm_apply_apply])⟩

/-- **Spheres and projective spaces, whole statement.** -/
theorem sphere_double_covering (n d : ℕ) (hd : 4 ≤ d) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nat.card (Aut v) = 2 ∧
      ∃ (Θ : ShapeSpace v ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
        (Θ₀ : ShapeSpace₀ v ≃ₜ Quot fun x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => y = x ∨ (y : EuclideanSpace ℝ (Fin (n + 1))) = -x),
        (∀ w : Realization v, Θ₀ (cls₀ w) = Quot.mk _ (Θ (cls w))) ∧
        (∀ σ ∈ Aut v, σ ≠ 1 → ∀ w w' : Realization v, IsRenamed σ w w' → (Θ (cls w') : EuclideanSpace ℝ (Fin (n + 1))) = -Θ (cls w)) ∧
        (∀ σ ∈ Aut v, σ ≠ 1 → ∀ w : Realization v, ¬ IsProjIso w.1 w.1 σ) ∧
        ∃ p : ShapeSpace v → ShapeSpace₀ v, (∀ w, p (cls w) = cls₀ w) ∧ IsCoveringMap p ∧ ∀ c, Nat.card (p ⁻¹' {c}) = 2 := by
  let S : Set (Fin (n + 1) → ℝ) := {x | ∑ i, x i ^ 2 = 1}
  have hS : IsBasic S := ⟨{∑ i, MvPolynomial.X i ^ 2 - 1}, ∅, by ext x; simp [S, sub_eq_zero]⟩
  have cl : ∀ (u : ℤˣ) (x : Fin (n + 1) → ℝ), x ∈ S → (fun i => ((u : ℤ) : ℝ) * x i) ∈ S := fun u x hx => by
    have : (((u : ℤ) : ℝ)) ^ 2 = 1 := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    show ∑ i, (((u : ℤ) : ℝ) * x i) ^ 2 = 1
    simp only [mul_pow, this, one_mul]; exact hx
  let _ : MulAction ℤˣ S :=
    { smul := fun u x => ⟨_, cl u x.1 x.2⟩
      one_smul := fun x => Subtype.ext (funext fun i => by show (((1 : ℤˣ) : ℤ) : ℝ) * x.1 i = _; simp)
      mul_smul := fun u u' x => Subtype.ext (funext fun i => by show (((u * u' : ℤˣ) : ℤ) : ℝ) * x.1 i = ((u : ℤ) : ℝ) * (((u' : ℤ) : ℝ) * x.1 i); push_cast; ring) }
  have act : ∀ (u : ℤˣ) (x : S) i, (u • x).1 i = ((u : ℤ) : ℝ) * x.1 i := fun _ _ _ => rfl
  have hb : ActsByBasicMaps ℤˣ S := Remarks.ActsByPolynomials.basic hS fun u => ⟨fun i => MvPolynomial.C ((u : ℤ) : ℚ) * MvPolynomial.X i, fun y i => by
    show ((u : ℤ) : ℝ) * y.1 i = _
    simp⟩
  have hne : S.Nonempty := ⟨Pi.single 0 1, by show ∑ i, (Pi.single 0 1 : Fin (n + 1) → ℝ) i ^ 2 = 1; simp [Pi.single_apply, Finset.sum_ite_eq']⟩
  have free : ∀ (u : ℤˣ) (x : S), u • x = x → u = 1 := fun u x e => by
    by_contra q
    have hu := (Int.units_eq_one_or u).resolve_left q
    have z : ∀ i, x.1 i = 0 := fun i => by
      have := act u x i
      rw [e, hu] at this
      push_cast at this; linarith
    have h1 : ∑ i, x.1 i ^ 2 = 1 := x.2
    simp [z] at h1
  obtain ⟨V, fV, v, s, Θ, Θ₀, h1, h2, h3, h4⟩ := theorem_C.1 d hd ℤˣ (theorem_C.2 d ℤˣ (by rw [Nat.card_eq_fintype_card, Fintype.card_units_int]; omega)) (Fin (n + 1)) S hS hne hb N
  let φ : S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).toHomeomorph.subtype fun x => by
    rw [mem_sphere_iff_norm, sub_zero, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    show _ ↔ ∑ i, x i ^ 2 = 1
    simp).symm
  have φv : ∀ (x : S) i, (φ x).1 i = x.1 i := fun x i => rfl
  let ψ : OrbitSpace ℤˣ S ≃ₜ Quot fun x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => y = x ∨ (y : EuclideanSpace ℝ (Fin (n + 1))) = -x :=
    Homeomorph.Quot.congr φ fun x y => by
      constructor
      · rintro ⟨u, rfl⟩
        rcases Int.units_eq_one_or u with rfl | rfl
        · left; rw [one_smul]
        · right; ext i
          show (((-1 : ℤˣ) : ℤ) : ℝ) * x.1 i = -(x.1 i); simp
      · rintro (h | h)
        · exact ⟨1, by rw [one_smul]; exact (φ.injective h).symm⟩
        · refine ⟨-1, Subtype.ext (funext fun i => ?_)⟩
          have : y.1 i = -(x.1 i) := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) => z i) h
          rw [this]
          show (((-1 : ℤˣ) : ℤ) : ℝ) * x.1 i = -(x.1 i); simp
  have : CompactSpace S := φ.symm.compactSpace
  obtain ⟨p, p1, p2, p3⟩ := free_covering (G := ℤˣ) (fun u => (hb u).1.subtype_mk _) free Θ Θ₀ h4
  -- the automorphism that is not 1
  have two : ∀ σ ∈ Aut v, σ ≠ 1 → (s (-1) : Equiv.Perm V) = σ := fun σ hσ ne => by
    obtain ⟨u, hu⟩ := s.surjective ⟨σ, hσ⟩
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [map_one] at hu; exact absurd (congrArg Subtype.val hu).symm ne
    · rw [hu]
  have neg : ∀ σ ∈ Aut v, σ ≠ 1 → ∀ w w' : Realization v, IsRenamed σ w w' → Θ (cls w') = (-1 : ℤˣ) • Θ (cls w) := fun σ hσ ne w w' hw => h3 (-1) w w' (by rw [two σ hσ ne]; exact hw)
  refine ⟨V, fV, v, h1, h2, ?_, Θ.trans φ, Θ₀.trans ψ, fun w => congrArg ψ (h4 w), fun σ hσ ne w w' hw => ?_, fun σ hσ ne w hw => ?_, p, p1, p2, fun c => ?_⟩
  · rw [← Nat.card_congr s.toEquiv, Nat.card_eq_fintype_card, Fintype.card_units_int]
  · ext i
    show (Θ (cls w')).1 i = -((Θ (cls w)).1 i)
    rw [neg σ hσ ne w w' hw, act]; simp
  · obtain ⟨w', hw', -⟩ := exists_renamed (⟨σ, hσ⟩ : Aut v) w
    have hw' : ∀ a, w'.1 (σ a) = w.1 a := hw'
    obtain ⟨g, k, hk⟩ := hw
    have e : cls w' = cls w := Quot.sound ⟨g, fun b => k (σ.symm b), fun b => ⟨(hk _).1, by
      have h5 := hw' (σ.symm b)
      have h6 := (hk (σ.symm b)).2
      rw [Equiv.apply_symm_apply] at h5 h6
      rw [h5]; exact h6⟩⟩
    have := neg σ hσ ne w w' hw'
    rw [e] at this
    exact absurd (free (-1) _ this.symm) (by decide)
  · rw [p3, Nat.card_eq_fintype_card, Fintype.card_units_int]

end NamelessShapes.Reflections
