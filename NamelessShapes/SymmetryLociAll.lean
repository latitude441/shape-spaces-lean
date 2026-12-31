/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.SymmetryLoci

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Hand proof and fidelity statement

Prescribed loci of symmetric classes, whole statement, and its examples

=== HAND PROOF
`symmetric_iff_fixed`. Let `w'` be `w` with the names changed by `σ`, so `w'_(σ a) = w_a`. A linear bijection that takes each `(1, w_a)` to a positive multiple of `(1, w_(σ a))` is the same as one that takes each `(1, w'_b)` to a positive multiple of `(1, w_b)`. So `σ` is a projective map of `w` to itself if and only if the renaming by `σ` fixes the class of `w`.
`symmetry_loci_printed`. Let `S` be the set of the `(x, t)` with `x ∈ X` and `t_j² = g_j(x)`; `{1,-1}^k` acts on it by the signs of the `t_j`, and `S/{1,-1}^k ≅ X` by `(x, t) ↦ x`. The group is a subgroup of `O(d)` without reflections, since `d ≥ k + 1`. Theorem D gives `P`, `s`, `Θ` and `W`. The element `u` fixes `(x, t)` if and only if `t_j = 0` for all `j` with `u_j = -1`, that is `g_j(x) = 0` for these `j`. The class of `w` contains the realization `W(Θ[w])`; by Theorem D (ii) the isometry `u` takes its vertex `a` to its vertex `s(u) a` if `u` fixes `Θ[w]`. Conversely by Corollary 1.2 an isometry that permutes the vertices of `W(y)` like `s(u)` comes from an element that fixes `y`, and this element is `u`.
`prescribed_zero_sets`. Take `g_j = f_j²`. The inequality `f_j² ≥ 0` holds everywhere, so `X` does not change, and `f_j² = 0` if and only if `f_j = 0`.
`circle_examples`. Let `X` be the circle `x² + y² = 1`, and `k = 1`. For `f = 1` there are no zeros on `X`, for `f = 0` all points are zeros. The function `f = y (1 - y)` is zero on `X` exactly at `(1, 0)`, `(-1, 0)` and `(0, 1)`.

=== FIDELITY
`X` is the set of all real solutions of finitely many equations, `k` weak inequalities `g_j ≥ 0` and finitely many strict inequalities with rational coefficients, not empty; `d ≥ max(4, k + 1)`. `symmetry_loci_printed`: a `d`-polytope with more than `N` vertices, an isomorphism `s` of `{1,-1}^k` to `Aut(P)`, a homeomorphism `Φ` from `M_0(P)` to `X`; for each class with names `[w]`, that is for each realization `w`, over the point `x = Φ[w]`: the stabilizer of the class is `{u : g_j(x) = 0 for all j with u_j = -1}` (stated for the renaming, and also for the projective maps of `w` to itself), and the class contains a realization `w'` on which exactly the elements of this stabilizer are induced by isometries of `ℝ^d`. This is the whole printed corollary, for each class with names.
`symmetricClasses v` is the set of the classes without names that contain a realization with a projective symmetry other than the identity. `prescribed_zero_sets` and `circle_examples` are the sentences after the corollary: `k` sets of zeros on a non-empty basic set; and polytopes with exactly two automorphisms whose space without names is a circle and for which no class, exactly three classes, or all classes are symmetric. They are stated for each `d ≥ 4`; the text has `d = 4`.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `symmetry_loci_printed` SAME as Corollary 6.3. `prescribed_zero_sets` SAME, `prescribed_zero_set` STRONGER and `circle_examples` STRONGER, for the text after it. `symmetric_iff_fixed` SAME as the sentence of Section 1.5 that an automorphism comes from a projective symmetry exactly for the classes that it fixes.
-/

open Set Topology MvPolynomial

namespace NamelessShapes.Reflections

open NamelessShapes.Challenge NamelessShapes.Solution

/-- `σ` is a projective map of `w` to itself if and only if the renaming by `σ` fixes the class of `w` -/
theorem symmetric_iff_fixed {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (σ : Aut v) (w : Realization v) :
    IsProjIso w.1 w.1 σ.1 ↔ ∀ w' : Realization v, IsRenamed σ.1 w w' → cls w' = cls w := by
  constructor
  · rintro ⟨g, k, hk⟩ w' hw'
    have hw' : ∀ a, w'.1 (σ.1 a) = w.1 a := hw'
    refine Quot.sound ⟨g, fun b => k (σ.1.symm b), fun b => ⟨(hk _).1, ?_⟩⟩
    have h5 := hw' (σ.1.symm b)
    have h6 := (hk (σ.1.symm b)).2
    rw [Equiv.apply_symm_apply] at h5 h6
    rw [h5]; exact h6
  · intro H
    obtain ⟨w', hw', -⟩ := exists_renamed σ w
    have hw2 : ∀ a, w'.1 (σ.1 a) = w.1 a := hw'
    obtain ⟨g, k, hk⟩ : PU6.IsProjIso w'.1 w.1 (Equiv.refl V) := Quotient.exact (show PT4.G.cl _ = PT4.G.cl _ from H w' hw')
    refine ⟨g, fun a => k (σ.1 a), fun a => ⟨(hk _).1, ?_⟩⟩
    rw [← hw2 a]; exact (hk (σ.1 a)).2

/-- **Prescribed symmetry loci, whole statement.** -/
theorem symmetry_loci_printed (d k n : ℕ) (hd : max 4 (k + 1) ≤ d) (E P : Finset (MvPolynomial (Fin n) ℚ)) (g : Fin k → MvPolynomial (Fin n) ℚ) (X : Set (Fin n → ℝ))
    (hX : X = {x | (∀ f ∈ E, aeval x f = 0) ∧ (∀ j, 0 ≤ aeval x (g j)) ∧ ∀ h ∈ P, 0 < aeval x h}) (hn : X.Nonempty) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : (Fin k → ℤˣ) ≃* Aut v) (Φ : ShapeSpace₀ v ≃ₜ X), N < Fintype.card V ∧ IsPolytope v ∧
      ∀ w : Realization v,
        (∀ u : Fin k → ℤˣ, (∀ w', IsRenamed (s u : Equiv.Perm V) w w' → cls w' = cls w) ↔ ∀ j, u j = -1 → aeval (Φ (cls₀ w)).1 (g j) = 0) ∧
        (∀ u : Fin k → ℤˣ, IsProjIso w.1 w.1 (s u : Equiv.Perm V) ↔ ∀ j, u j = -1 → aeval (Φ (cls₀ w)).1 (g j) = 0) ∧
        ∃ w' : Realization v, cls w' = cls w ∧ ∀ u : Fin k → ℤˣ,
          (∃ r : O d, ∀ a, r (point (w'.1 a)) = point (w'.1 ((s u : Equiv.Perm V) a))) ↔ ∀ w₂, IsRenamed (s u : Equiv.Perm V) w w₂ → cls w₂ = cls w := by
  have hX : X = PT4.Cor.Sol E g P := hX
  subst hX
  let _ := PT4.Cor.flip E g P
  obtain ⟨h, hh⟩ := sign_quotient_formula E g P
  have hne : (PT4.Cor.Rt E g P).Nonempty := by
    obtain ⟨o, -⟩ := h.surjective ⟨_, hn.some_mem⟩
    exact ⟨_, (Quot.exists_rep o).choose.2⟩
  have hb : ActsByBasicMaps (Fin k → ℤˣ) (PT4.Cor.Rt E g P) := fun u =>
    PT4.Cor.poly_basic (PT4.Cor.Rt_basic E g P) (Sum.elim (fun i => X (.inl i)) fun j => C ((u j : ℤ) : ℚ) * X (.inr j)) fun y i => by
      rcases i with i | j
      · simp; rfl
      · simp; rfl
  have nr : ∀ u, ¬ IsReflection (((PT4.Cor.sg d).comp (Short4.A.dg k d)) u) := fun u => Short4.A.sg_noref (Short4.A.dg_prod ((le_max_right _ _).trans hd) u)
  obtain ⟨V, fV, v, s, Θ, W, h1, h2, h3⟩ := theorem_D_no_marks ((le_max_left _ _).trans hd) ((PT4.Cor.sg d).comp (Short4.A.dg k d))
    ((PT4.Cor.sg_inj _).comp (Short4.A.dg_inj (by have := (le_max_right _ _).trans hd; omega))) (PT4.Cor.Rt E g P) (PT4.Cor.Rt_basic E g P) hne hb (fun u hu => absurd hu (nr u)) N
  obtain ⟨Θ₀, h4⟩ := orbit_homeo s Θ h3.equivariant
  -- the stabilizers in S
  have stab : ∀ (y : PT4.Cor.Rt E g P) (u : Fin k → ℤˣ), u • y = y ↔ ∀ j, u j ≠ 1 → aeval (h (Quot.mk _ y)).1 (g j) = 0 := fun y u => by
    rw [hh]
    have s2 : ∀ j, (u • y).1 (.inr j) = ((u j : ℤ) : ℝ) * y.1 (.inr j) := fun _ => rfl
    constructor
    · intro e j hj
      have h1 := s2 j
      rw [e, (Int.units_eq_one_or (u j)).resolve_left hj] at h1
      have h2 : y.1 (.inr j) = 0 := by push_cast at h1; linarith
      rw [← y.2.2.2 j, h2]; ring
    · intro H
      refine Subtype.ext (funext fun i => ?_)
      rcases i with i | j
      · rfl
      · rw [s2]
        by_cases hj : u j = 1
        · rw [hj]; simp
        · have h1 := H j hj
          rw [← y.2.2.2 j] at h1
          rw [pow_eq_zero_iff two_ne_zero |>.1 h1, mul_zero]
  have key : ∀ (w : Realization v) (u : Fin k → ℤˣ), (∀ w', IsRenamed (s u : Equiv.Perm V) w w' → cls w' = cls w) ↔ u • Θ (cls w) = Θ (cls w) := fun w u => by
    constructor
    · intro H
      obtain ⟨w', hw', -⟩ := exists_renamed (s u) w
      rw [← h3.equivariant u w w' hw', H w' hw']
    · intro e w' hw'
      exact Θ.injective ((h3.equivariant u w w' hw').trans e)
  have val : ∀ w : Realization v, (Θ₀.trans h) (cls₀ w) = h (Quot.mk _ (Θ (cls w))) := fun w => congrArg h (h4 w)
  have sg : ∀ (u : Fin k → ℤˣ) (p : Fin k → Prop), (∀ j, u j = -1 → p j) ↔ ∀ j, u j ≠ 1 → p j := fun u p =>
    forall_congr' fun j => ⟨fun H q => H ((Int.units_eq_one_or _).resolve_left q), fun H q => H (by rw [q]; decide)⟩
  have loc : ∀ (w : Realization v) (u : Fin k → ℤˣ), (∀ w', IsRenamed (s u : Equiv.Perm V) w w' → cls w' = cls w) ↔ ∀ j, u j = -1 → aeval ((Θ₀.trans h) (cls₀ w)).1 (g j) = 0 := fun w u => by
    rw [key, stab, val, sg]
  refine ⟨V, fV, v, s, Θ₀.trans h, h1, h2, fun w => ⟨loc w, fun u => (symmetric_iff_fixed (s u) w).trans (loc w u), ?_⟩⟩
  generalize hy : Θ (cls w) = y
  have e : Θ (cls (W y)) = y := (congrArg Θ (h3.inClass y)).trans (Θ.apply_symm_apply y)
  refine ⟨W y, Θ.injective (e.trans hy.symm), fun u => ?_⟩
  rw [key, hy]
  constructor
  · rintro ⟨r, hr⟩
    have c := corollary_1_2 (Fin k → ℤˣ) d _ _ V v s Θ W h3 y r.toLinearEquiv.toLinearMap.toAffineMap
    obtain ⟨u', h5, h6⟩ := c.1 (by
      ext z; constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨_, (hr a).symm⟩
      · rintro ⟨a, rfl⟩
        exact ⟨_, ⟨(s u : Equiv.Perm V).symm a, rfl⟩, (hr _).trans (by rw [Equiv.apply_symm_apply])⟩)
    have h7 : (s u : Equiv.Perm V) = (s u' : Equiv.Perm V) := Equiv.ext fun a => (W y).2.1.2.injective (by
      have h8 := h3.isometry u' y a
      rw [h5] at h8
      exact (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.injective ((hr a).symm.trans ((h6 _).trans h8)))
    rw [s.injective (Subtype.ext h7)]; exact h5
  · intro e2
    exact ⟨_, fun a => (h3.isometry u y a).trans (by rw [e2])⟩

/-- **Prescribed sets of zeros.** Let `X` be a non-empty basic set and let `f_1, …, f_k` be polynomials with rational coefficients. For `d ≥ max(4, k+1)` there is a `d`-polytope with `Aut(P) = {1,-1}^k` and `M_0(P) ≅ X` such that `s(u)` is a projective symmetry
of a realization over `x` if and only if `f_j(x) = 0` for all `j` with `u_j = -1`. -/
theorem prescribed_zero_sets (d k n : ℕ) (hd : max 4 (k + 1) ≤ d) (X : Set (Fin n → ℝ)) (hX : IsBasic X) (hn : X.Nonempty) (f : Fin k → MvPolynomial (Fin n) ℚ) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : (Fin k → ℤˣ) ≃* Aut v) (Φ : ShapeSpace₀ v ≃ₜ X), N < Fintype.card V ∧ IsPolytope v ∧
      ∀ (w : Realization v) (u : Fin k → ℤˣ), IsProjIso w.1 w.1 (s u : Equiv.Perm V) ↔ ∀ j, u j = -1 → aeval (Φ (cls₀ w)).1 (f j) = 0 := by
  obtain ⟨E, P, h⟩ := hX
  obtain ⟨V, fV, v, s, Φ, h1, h2, h3⟩ := symmetry_loci_printed d k n hd E P (fun j => f j ^ 2) X (by
    rw [h]; ext x
    exact ⟨fun q => ⟨q.1, fun j => by rw [map_pow]; exact sq_nonneg _, q.2⟩, fun q => ⟨q.1, q.2.2⟩⟩) hn N
  refine ⟨V, fV, v, s, Φ, h1, h2, fun w u => ((h3 w).2.1 u).trans ?_⟩
  simp only [map_pow, pow_eq_zero_iff two_ne_zero]

/-- the classes without names that contain a realization with a projective symmetry other than the identity -/
def symmetricClasses {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Set (ShapeSpace₀ v) := {c | ∃ w : Realization v, cls₀ w = c ∧ ∃ σ ∈ Aut v, σ ≠ 1 ∧ IsProjIso w.1 w.1 σ}

/-- **One prescribed set of zeros.** A polytope with exactly two automorphisms, with `M_0(P) ≅ X`, whose symmetric classes are exactly those over the zeros of `f`. -/
theorem prescribed_zero_set (d n : ℕ) (hd : 4 ≤ d) (X : Set (Fin n → ℝ)) (hX : IsBasic X) (hn : X.Nonempty) (f : MvPolynomial (Fin n) ℚ) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (Φ : ShapeSpace₀ v ≃ₜ X), N < Fintype.card V ∧ IsPolytope v ∧ Nat.card (Aut v) = 2 ∧
      ∀ c, c ∈ symmetricClasses v ↔ aeval (Φ c).1 f = 0 := by
  obtain ⟨V, fV, v, s, Φ, h1, h2, h3⟩ := prescribed_zero_sets d 1 n (by simpa using hd) X hX hn (fun _ => f) N
  refine ⟨V, fV, v, Φ, h1, h2, ?_, fun c => ⟨?_, fun hc => ?_⟩⟩
  · rw [← Nat.card_congr s.toEquiv, Nat.card_eq_fintype_card]; simp [Fintype.card_units_int]
  · rintro ⟨w, rfl, σ, hσ, ne, hw⟩
    obtain ⟨u, hu⟩ := s.surjective ⟨σ, hσ⟩
    refine (h3 w u).1 (by rw [hu]; exact hw) 0 ((Int.units_eq_one_or _).resolve_left fun q => ne ?_)
    have u1 : u = 1 := funext fun j => by rw [Subsingleton.elim j 0]; exact q
    rw [u1, map_one] at hu; exact (congrArg Subtype.val hu).symm
  · obtain ⟨w, rfl⟩ := Quot.exists_rep c
    refine ⟨w, rfl, s fun _ => -1, (s _).2, fun q => ?_, (h3 w _).2 fun _ _ => hc⟩
    have := congrFun (s.injective ((Subtype.ext q : s (fun _ => -1) = 1).trans (map_one s).symm)) 0
    exact absurd this (by decide)

/-- the circle in the plane -/
def planeCircle : Set (Fin 2 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 = 1}

/-- **The space without names does not show where the symmetry is.** For each `d ≥ 4` there are three `d`-polytopes with exactly two automorphisms and with a circle as the space without names, for which no class, exactly three classes, and all classes are symmetric. -/
theorem circle_examples (d : ℕ) (hd : 4 ≤ d) (N : ℕ) :
    (∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nat.card (Aut v) = 2 ∧ Nonempty (ShapeSpace₀ v ≃ₜ planeCircle) ∧ symmetricClasses v = ∅) ∧
    (∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nat.card (Aut v) = 2 ∧ Nonempty (ShapeSpace₀ v ≃ₜ planeCircle) ∧ (symmetricClasses v).ncard = 3) ∧
    (∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nat.card (Aut v) = 2 ∧ Nonempty (ShapeSpace₀ v ≃ₜ planeCircle) ∧ symmetricClasses v = Set.univ) := by
  have hX : IsBasic planeCircle := ⟨{X 0 ^ 2 + X 1 ^ 2 - 1}, ∅, by ext x; simp [planeCircle, sub_eq_zero]⟩
  have hn : planeCircle.Nonempty := ⟨![1, 0], by simp [planeCircle]⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨V, fV, v, Φ, h1, h2, h3, h4⟩ := prescribed_zero_set d 2 hd planeCircle hX hn 1 N
    exact ⟨V, fV, v, h1, h2, h3, ⟨Φ⟩, Set.eq_empty_of_forall_notMem fun c hc => by have := (h4 c).1 hc; simp at this⟩
  · obtain ⟨V, fV, v, Φ, h1, h2, h3, h4⟩ := prescribed_zero_set d 2 hd planeCircle hX hn (X 1 * (1 - X 1)) N
    refine ⟨V, fV, v, h1, h2, h3, ⟨Φ⟩, ?_⟩
    have e : (fun c => (Φ c).1) '' symmetricClasses v = {![1, 0], ![-1, 0], ![0, 1]} := by
      ext x
      constructor
      · rintro ⟨c, hc, rfl⟩
        have q := (h4 c).1 hc
        have c1 : (Φ c).1 0 ^ 2 + (Φ c).1 1 ^ 2 = 1 := (Φ c).2
        simp only [map_mul, map_sub, map_one, aeval_X] at q
        have ex : ∀ a b : ℝ, (Φ c).1 0 = a → (Φ c).1 1 = b → (Φ c).1 = ![a, b] := fun a b q1 q2 => by
          funext i; fin_cases i; exacts [q1, q2]
        rcases mul_eq_zero.1 q with q | q
        · rw [q] at c1
          have : ((Φ c).1 0 - 1) * ((Φ c).1 0 + 1) = 0 := by linear_combination c1
          rcases mul_eq_zero.1 this with r | r
          · left; exact ex _ _ (by linarith) q
          · right; left; exact ex _ _ (by linarith) q
        · have q' : (Φ c).1 1 = 1 := by linarith
          rw [q'] at c1
          right; right; exact ex _ _ (by nlinarith) q'
      · have mk : ∀ y ∈ planeCircle, y 1 * (1 - y 1) = 0 → y ∈ (fun c => (Φ c).1) '' symmetricClasses v := fun y hy q => by
          refine ⟨Φ.symm ⟨y, hy⟩, (h4 _).2 ?_, by simp⟩
          rw [Φ.apply_symm_apply]; simpa using q
        rintro (rfl | rfl | rfl)
        · exact mk _ (by simp [planeCircle]) (by simp)
        · exact mk _ (by simp [planeCircle]) (by simp)
        · exact mk _ (by simp [planeCircle]) (by simp)
    rw [← Set.ncard_image_of_injective _ (Subtype.val_injective.comp Φ.injective)]
    show ((fun c => (Φ c).1) '' symmetricClasses v).ncard = 3
    rw [e, Set.ncard_eq_three]
    refine ⟨_, _, _, fun q => ?_, fun q => ?_, fun q => ?_, rfl⟩
    · have := congrFun q 0; norm_num at this
    · have := congrFun q 0; norm_num at this
    · have := congrFun q 0; norm_num at this
  · obtain ⟨V, fV, v, Φ, h1, h2, h3, h4⟩ := prescribed_zero_set d 2 hd planeCircle hX hn 0 N
    exact ⟨V, fV, v, h1, h2, h3, ⟨Φ⟩, Set.eq_univ_of_forall fun c => (h4 c).2 (by simp)⟩

end NamelessShapes.Reflections
