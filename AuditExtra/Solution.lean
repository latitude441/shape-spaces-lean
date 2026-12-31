/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.Solution
public import NamelessShapes.PrintedSolution
public import NamelessShapes.MirrorDimensionFour
public import AuditExtra.Challenge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Proofs of the statements of `AuditExtra/Challenge.lean`

Each theorem is one of the folder `NamelessShapes/` under a second name, except the second half of `Theorem_8_9`:
`nine_attained` in `NamelessShapes/MirrorDimensionFour.lean` is about one triangle, and here an affine map carries it to every
pair of triangles.

=== HAND PROOF (Theorem 8.9)
First half. This is `mirror_compact_four`: the shape space with names has one element and there are at most nine names.
Second half. Let `T_0` be the triangle `tri` with the vertices `(0,0)`, `(1,0)`, `(0,1)`, and let `p`, `q` be triangles, that is `2`-polytopes with three names.
(1) The edges `p_1 - p_0` and `p_2 - p_0` are linearly independent (`det_ne`). If not, there is a vector `n ≠ 0` orthogonal to both. The affine function `x ↦ ⟨n, x - p_0⟩` is `0` at the three vertices. They span the plane, so it is `0` everywhere, and its value at `p_0 + n` gives `|n|² = 0`, a contradiction.
(2) So there is an affine bijection of the plane that takes `T_0` to `p`, and one that takes `T_0` to `q`. Together they give an affine bijection `L` of `ℝ^4` with `L(T_0 × T_0) = p × q`, vertex by vertex (`exists_affine`).
(3) `L` takes polytopes to polytopes with the same faces (`polytope_map`, `face_iff`), and `L ∘ T ∘ L⁻¹` is an affine reflection for each affine reflection `T` (`reflection_map`).
(4) By `nine_attained` the product `T_0 × T_0` is a `4`-polytope, an affine reflection permutes its vertices, and each polytope with the same face lattice is projectively equivalent to it with names. By (3) the first two hold for `p × q`. By the third, two realizations of `p × q` are realizations of `T_0 × T_0`, so they have the same class. The shape space with names of `p × q` is one point, and its component is compact.

=== FIDELITY (Theorem 8.9)
The definitions are those of `NamelessShapes/Challenge.lean`. "An affine reflection takes the set of the vertices of `w` onto itself" is `T '' Set.range w.1 = Set.range w.1`. "Projectively unique" is: the shape space with names is one point.
"Nine is attained" is stated for the product of every two triangles, with the hypothesis on the mirror and the component; the print says "the product of two triangles". No cited theorem is a hypothesis.
-/

namespace AuditExtra.Solution

open NamelessShapes.Challenge AuditExtra.Challenge

/-! ## Affine maps in coordinates -/

/-- An affine function in coordinates: `f x = b + a · x`. Proof: `b = f 0`, and `a_k` is the value of the linear part at the unit vector `e_k`. -/
theorem coords {d : ℕ} (f : (Fin d → ℝ) →ᵃ[ℝ] ℝ) : ∃ (b : ℝ) (a : Fin d → ℝ), ∀ x, f x = b + ∑ k, a k * x k := by
  refine ⟨f 0, fun k => f.linear (Pi.single k 1), fun x => ?_⟩
  have h1 : f x = f.linear x + f 0 := by
    have := f.map_vadd 0 x
    simpa using this
  rw [h1, LinearMap.pi_apply_eq_sum_univ f.linear x, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, mul_comm]
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

/-- the affine function `b + a · x` -/
noncomputable def form {d : ℕ} (b : ℝ) (a : Fin d → ℝ) : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
  (∑ k, a k • (LinearMap.proj k : (Fin d → ℝ) →ₗ[ℝ] ℝ)).toAffineMap + AffineMap.const ℝ _ b

theorem form_apply {d : ℕ} (b : ℝ) (a x : Fin d → ℝ) : form b a x = b + ∑ k, a k * x k := by
  simp [form, add_comm]

/-! ## Faces and polytopes under a bijective affine map -/

variable {V : Type} {d : ℕ}

theorem face_map (L : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) (v : V → Fin d → ℝ) {Z : Set V} (h : IsFace v Z) : IsFace (fun i => L (v i)) Z := by
  obtain ⟨b, a, h1, h2⟩ := h
  obtain ⟨b', a', h'⟩ := coords ((form b a).comp L.symm.toAffineMap)
  have e : ∀ i, b' + ∑ k, a' k * L (v i) k = b + ∑ k, a k * v i k := fun i => by
    rw [← h', ← form_apply]
    simp
  refine ⟨b', a', fun i => by rw [e]; exact h1 i, ?_⟩
  rw [h2]
  ext i
  simp only [Set.mem_ofPred_eq, e]

theorem face_iff (L : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) (v : V → Fin d → ℝ) (Z : Set V) : IsFace v Z ↔ IsFace (fun i => L (v i)) Z :=
  ⟨face_map L v, fun h => by simpa using face_map L.symm _ h⟩

theorem polytope_map (L : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) (v : V → Fin d → ℝ) (h : IsPolytope v) : IsPolytope fun i => L (v i) := by
  have r : ∀ s : Set V, (fun i => L (v i)) '' s = L '' (v '' s) := fun s => (Set.image_image _ _ _).symm
  refine ⟨?_, fun s x hx => h.2 s x ?_⟩
  · have e : Set.range (fun i => L (v i)) = L '' Set.range v := by rw [← Set.image_univ, r, Set.image_univ]
    rw [e]
    exact (AffineEquiv.span_eq_top_iff L).1 h.1
  · rw [r] at hx
    have := AffineMap.image_convexHull L.toAffineMap (v '' s)
    simp only [AffineEquiv.coe_toAffineMap] at this
    rw [← this] at hx
    exact (L.injective.mem_set_image).1 hx

theorem reflection_map (L : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) {T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)} (h : IsAffineReflection T) :
    IsAffineReflection (L.toAffineMap.comp (T.comp L.symm.toAffineMap)) := by
  obtain ⟨h1, h2, b, a, h3, h4⟩ := h
  refine ⟨fun e => h1 ?_, fun x => by simp [h2], ?_⟩
  · ext1 x
    have := DFunLike.congr_fun e (L x)
    simpa using this
  · obtain ⟨b', a', h'⟩ := coords ((form b a).comp L.symm.toAffineMap)
    have e : ∀ x, b' + ∑ k, a' k * x k = b + ∑ k, a k * L.symm x k := fun x => by
      rw [← h', ← form_apply]
      simp
    refine ⟨b', a', fun h0 => h3 ?_, fun x hx => ?_⟩
    · subst h0
      have c : ∀ y : Fin d → ℝ, ∑ k, a k * y k = b' - b := fun y => by
        have := e (L y)
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, AffineEquiv.symm_apply_apply] at this
        linarith
      have c0 : (0 : ℝ) = b' - b := by simpa using c 0
      funext k
      have := c (Pi.single k 1)
      rw [← c0] at this
      simpa [Pi.single_apply] using this
    · have := h4 (L.symm x) (by rw [← e]; exact hx)
      simp [this]

/-! ## Two triangles -/

/-- The two edges at a vertex of a triangle are linearly independent: step (1) of the hand proof. -/
theorem det_ne {p : Fin 3 → Fin 2 → ℝ} (h : IsPolytope p) : (p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0) ≠ 0 := by
  intro D
  -- a direction `n ≠ 0` that is orthogonal to both edges at the vertex `p 0`
  obtain ⟨n, n0, n1, n2⟩ : ∃ n : Fin 2 → ℝ, n ≠ 0 ∧ n 0 * (p 1 0 - p 0 0) + n 1 * (p 1 1 - p 0 1) = 0 ∧ n 0 * (p 2 0 - p 0 0) + n 1 * (p 2 1 - p 0 1) = 0 := by
    by_cases u : p 1 0 - p 0 0 = 0 ∧ p 1 1 - p 0 1 = 0
    · by_cases w : p 2 0 - p 0 0 = 0 ∧ p 2 1 - p 0 1 = 0
      · exact ⟨![1, 0], fun e => by simpa using congrFun e 0, by simp [u.1], by simp [w.1]⟩
      · refine ⟨![-(p 2 1 - p 0 1), p 2 0 - p 0 0], fun e => w ⟨by simpa using congrFun e 1, ?_⟩, by simp [u.1, u.2], ?_⟩
        · have := congrFun e 0
          simp only [Matrix.cons_val_zero, Pi.zero_apply, neg_eq_zero] at this
          exact this
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · refine ⟨![-(p 1 1 - p 0 1), p 1 0 - p 0 0], fun e => u ⟨by simpa using congrFun e 1, ?_⟩, ?_, ?_⟩
      · have := congrFun e 0
        simp only [Matrix.cons_val_zero, Pi.zero_apply, neg_eq_zero] at this
        exact this
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  let f := form (-(n 0 * p 0 0 + n 1 * p 0 1)) n
  have fv : ∀ x, f x = -(n 0 * p 0 0 + n 1 * p 0 1) + (n 0 * x 0 + n 1 * x 1) := fun x => by
    rw [show f x = _ from form_apply _ _ _, Fin.sum_univ_two]
  have f0 : ∀ i, f (p i) = 0 := fun i => by
    rw [fv]
    fin_cases i
    · show -(n 0 * p 0 0 + n 1 * p 0 1) + (n 0 * p 0 0 + n 1 * p 0 1) = 0; ring
    · show -(n 0 * p 0 0 + n 1 * p 0 1) + (n 0 * p 1 0 + n 1 * p 1 1) = 0; linarith
    · show -(n 0 * p 0 0 + n 1 * p 0 1) + (n 0 * p 2 0 + n 1 * p 2 1) = 0; linarith
  have all : f = AffineMap.const ℝ _ 0 := AffineMap.ext_on h.1 (by rintro _ ⟨i, rfl⟩; simp [f0 i])
  have z : ∀ x, f x = 0 := fun x => by rw [all]; rfl
  have a := z 0
  have b := z n
  rw [fv] at a b
  simp only [Pi.zero_apply, mul_zero, add_zero] at a
  rw [a, zero_add] at b
  refine n0 (funext fun k => ?_)
  fin_cases k
  · show n 0 = 0; nlinarith [mul_self_nonneg (n 0), mul_self_nonneg (n 1)]
  · show n 1 = 0; nlinarith [mul_self_nonneg (n 0), mul_self_nonneg (n 1)]

/-- the linear part of the affine map that takes the product of the standard triangles to the product of `p` and `q` -/
def lin (p q : Fin 3 → Fin 2 → ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := ![x 0 * (p 1 0 - p 0 0) + x 1 * (p 2 0 - p 0 0), x 0 * (p 1 1 - p 0 1) + x 1 * (p 2 1 - p 0 1),
    x 2 * (q 1 0 - q 0 0) + x 3 * (q 2 0 - q 0 0), x 2 * (q 1 1 - q 0 1) + x 3 * (q 2 1 - q 0 1)]
  map_add' x y := by
    funext k
    fin_cases k <;> simp <;> ring
  map_smul' c x := by
    funext k
    fin_cases k <;> simp <;> ring

theorem two_zero {a b c e x y : ℝ} (D : a * e - b * c ≠ 0) (h1 : x * a + y * c = 0) (h2 : x * b + y * e = 0) : x = 0 ∧ y = 0 :=
  ⟨(mul_eq_zero.1 (by linear_combination e * h1 - c * h2 : x * (a * e - b * c) = 0)).resolve_right D,
    (mul_eq_zero.1 (by linear_combination a * h2 - b * h1 : y * (a * e - b * c) = 0)).resolve_right D⟩

/-- The linear part is injective, by `det_ne` for both triangles: a part of step (2). -/
theorem lin_injective {p q : Fin 3 → Fin 2 → ℝ} (hp : IsPolytope p) (hq : IsPolytope q) : Function.Injective (lin p q) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have e0 : x 0 * (p 1 0 - p 0 0) + x 1 * (p 2 0 - p 0 0) = 0 := congrFun hx 0
  have e1 : x 0 * (p 1 1 - p 0 1) + x 1 * (p 2 1 - p 0 1) = 0 := congrFun hx 1
  have e2 : x 2 * (q 1 0 - q 0 0) + x 3 * (q 2 0 - q 0 0) = 0 := congrFun hx 2
  have e3 : x 2 * (q 1 1 - q 0 1) + x 3 * (q 2 1 - q 0 1) = 0 := congrFun hx 3
  obtain ⟨a, b⟩ := two_zero (det_ne hp) e0 e1
  obtain ⟨c, e⟩ := two_zero (det_ne hq) e2 e3
  funext k
  fin_cases k
  exacts [a, b, c, e]

open NamelessShapes.Reflections in
/-- Step (2) of the hand proof: one affine bijection takes the product of two standard triangles to the product of `p` and `q`. -/
theorem exists_affine {p q : Fin 3 → Fin 2 → ℝ} (hp : IsPolytope p) (hq : IsPolytope q) :
    ∃ L : (Fin 4 → ℝ) ≃ᵃ[ℝ] (Fin 4 → ℝ), planeProduct p q = fun x => L (triTri x) := by
  refine ⟨(LinearEquiv.ofInjectiveEndo _ (lin_injective hp hq)).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ _ ![p 0 0, p 0 1, q 0 0, q 0 1]), ?_⟩
  funext ⟨i, j⟩ k
  have e : ∀ x : Fin 4 → ℝ, ((LinearEquiv.ofInjectiveEndo _ (lin_injective hp hq)).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ _ ![p 0 0, p 0 1, q 0 0, q 0 1])) x =
      ![p 0 0, p 0 1, q 0 0, q 0 1] + lin p q x := fun x => rfl
  rw [e]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [planeProduct, lin, triTri, tri]

/-! ## The ten main statements -/

open NamelessShapes.Reflections in
/-- **Theorem 8.9.** The words of the statement are in `AuditExtra/Challenge.lean`; the hand proof and the fidelity statement are in the header of this file. -/
theorem Theorem_8_9 : AuditExtra.Challenge.Theorem_8_9 := by
  refine ⟨fun V _ v hv ⟨w, T, hT, hs, hK⟩ => ?_, fun p q hp hq => ?_⟩
  · have := Fintype.ofFinite V
    obtain ⟨-, h1, h2⟩ := mirror_compact_four v hv w T hT hs hK
    obtain ⟨hsub, -⟩ := Nat.card_eq_one_iff_unique.1 h1
    exact ⟨⟨cls w, fun c' => Subsingleton.elim _ _⟩, by rw [Nat.card_eq_fintype_card]; exact h2⟩
  · obtain ⟨L, hL⟩ := exists_affine hp hq
    obtain ⟨t1, -, t2, -, T, t3, t4⟩ := nine_attained
    have P : IsPolytope (planeProduct p q) := by rw [hL]; exact polytope_map L triTri t1
    have F : ∀ Z, IsFace triTri Z ↔ IsFace (planeProduct p q) Z := fun Z => by rw [hL]; exact face_iff L triTri Z
    let r : Realization (planeProduct p q) := ⟨planeProduct p q, P, fun Z => by simp⟩
    -- each realization of the product is a realization of the standard product, and that one is projectively unique
    have one : Subsingleton (ShapeSpace (planeProduct p q)) := by
      refine ⟨fun c c' => ?_⟩
      induction c using Quot.ind with | _ w => ?_
      induction c' using Quot.ind with | _ w' => ?_
      have a := fun u : Realization (planeProduct p q) => t2 _ u.1 u.2.1 (Equiv.refl _) fun Z => (F Z).trans (u.2.2 Z)
      exact Quot.sound (PT4.G.proj_trans (PT4.G.proj_symm (a w)) (a w'))
    refine ⟨P, by simp, r, _, reflection_map L t3, ?_, ?_⟩
    · show _ '' Set.range (planeProduct p q) = Set.range (planeProduct p q)
      have e : Set.range (planeProduct p q) = L '' Set.range triTri := by rw [hL, ← Set.range_comp]; rfl
      rw [e]
      conv_rhs => rw [← t4]
      ext x
      simp
    · have : connectedComponent (cls r) = {cls r} := Set.eq_singleton_iff_unique_mem.2 ⟨mem_connectedComponent, fun c _ => Subsingleton.elim _ _⟩
      rw [this]
      exact isCompact_singleton

theorem Theorem_A : AuditExtra.Challenge.Theorem_A := NamelessShapes.Solution.theorem_A

theorem Theorem_B : AuditExtra.Challenge.Theorem_B := NamelessShapes.Solution.theorem_B

theorem Corollary_1_1 : AuditExtra.Challenge.Corollary_1_1 := NamelessShapes.Solution.corollary_1_1

theorem Theorem_C : AuditExtra.Challenge.Theorem_C := NamelessShapes.Solution.theorem_C_print

theorem Theorem_D : AuditExtra.Challenge.Theorem_D := NamelessShapes.Solution.theorem_D_print

theorem Corollary_1_2 : AuditExtra.Challenge.Corollary_1_2 := NamelessShapes.Solution.corollary_1_2_print

theorem Corollary_1_3 : AuditExtra.Challenge.Corollary_1_3 := NamelessShapes.Solution.corollary_1_3

theorem Corollary_1_4 : AuditExtra.Challenge.Corollary_1_4 := NamelessShapes.Solution.corollary_1_4

theorem Theorem_E : AuditExtra.Challenge.Theorem_E := NamelessShapes.Solution.theorem_E

/-! ## Five more statements -/

theorem Theorem_4_3 : AuditExtra.Challenge.Theorem_4_3 := NamelessShapes.Solution.theorem_4_3_print

theorem Corollary_4_4 : AuditExtra.Challenge.Corollary_4_4 := NamelessShapes.Solution.corollary_4_4_print

theorem Corollary_4_5 : AuditExtra.Challenge.Corollary_4_5 := NamelessShapes.Solution.corollary_4_5_print

theorem Corollary_4_6 : AuditExtra.Challenge.Corollary_4_6 := NamelessShapes.Solution.corollary_4_6_print

theorem Condition_needed : AuditExtra.Challenge.Condition_needed := NamelessShapes.Solution.condition_is_needed

end AuditExtra.Solution
