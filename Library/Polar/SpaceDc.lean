/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Polar.Gen
public import Library.Universal.Imp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

Cones with both descriptions in every dimension, the exchange of the two descriptions, and the step to polytopes.
(farkas) Let l > 0 at finitely many vectors x_i, and let y satisfy each linear inequality that all x_i satisfy. If l(y) > 0, then y / l(y) is in the hull of the points x_i / l(x_i), for else a hyperplane separates it, f(y)/l(y) < u < f(x_i)/l(x_i), and f - u l is a valid form that is < 0 at y. If l(y) = 0, then for each form f the form f + N l is valid for large N, so f(y) >= 0 for all f and y = 0. (Dc) x lists the rays, h the forms, h_f(x_i) >= 0; the zeros of h_f determine h_f up to a factor, the zeros at x_i determine x_i up to a factor; each valid vector is a combination of the x_i with coefficients >= 0, each valid form such a combination of the h_f. The definition is symmetric (`Dc.dual`). (Dc.poly, Dc.facets) In an affine chart l = 1 the x_i are the vertices of a polytope: the sum of the forms that are 0 at x_j is 0 at x_j only. A facet is the zero set of a form sum c_f h_f, so it lies in the zero set of one h_f with c_f > 0, and it is maximal. (Eqv.dual) A linear map up to positive factors on the x_i gives the transposed inverse on the h_f, if the zeros agree.

Notes on the statements. IsPolytope, IsFace, IsFacet, IsProjIso are the definitions. `Cht x w` says: a linear isomorphism carries (1, w_i) to a positive multiple of x_i. No cited theorem, no table.

=== STATEMENTS
* farkas, poly, facets : (A) `farkas`: let x_i be finitely many vectors of R^n on the positive side of one hyperplane. A vector y that satisfies each linear inequality >= 0 that all x_i satisfy is a combination of the x_i with coefficients >= 0. (B) `Dc` is a definition: finitely many vectors x_i and finitely many forms h_f of R^n that describe one pointed cone with interior, the x_i its rays, each once, the h_f its facets, each once.
* rep : a linear form is the product with a vector
* val : a valid form as a combination of the facet forms, with its zeros
* same : The faces depend only on the zeros
* proj : Projective equivalence in terms of vectors
-/

/-! # Polar: space dc

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

namespace PT4.Du

open PT4Fin

abbrev Ed (n : ℕ) := Fin n → ℝ

/-- a linear form is the product with a vector -/
theorem rep {n : ℕ} (f : Dual ℝ (Ed n)) : ∃ z : Ed n, ∀ y, f y = z ⬝ᵥ y := by
  refine ⟨fun i => f (Pi.single i 1), fun y => ?_⟩
  conv_lhs => rw [show y = ∑ i, y i • (Pi.single i (1 : ℝ) : Ed n) from by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- the form of a vector -/
def fr {n : ℕ} (z : Ed n) : Dual ℝ (Ed n) where
  toFun y := z ⬝ᵥ y
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := by simp

/-- FARKAS for finitely many vectors on one side of a hyperplane -/
theorem farkas {ι : Type} [Fintype ι] {n : ℕ} (x : ι → Ed n) (l : Ed n) (hl : ∀ i, 0 < l ⬝ᵥ x i) (y : Ed n) (hy : ∀ g : Ed n, (∀ i, 0 ≤ g ⬝ᵥ x i) → 0 ≤ g ⬝ᵥ y) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ y = ∑ i, c i • x i := by
  classical
  have ly := hy l fun i => (hl i).le
  rcases ly.lt_or_eq with h | h
  · let q : ι → Ed n := fun i => (l ⬝ᵥ x i)⁻¹ • x i
    have mem : (l ⬝ᵥ y)⁻¹ • y ∈ convexHull ℝ (Set.range q) := by
      by_contra hn
      obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ (Set.range q)) ((Set.finite_range q).isCompact_convexHull ℝ).isClosed hn
      obtain ⟨z, hz⟩ := rep f.toLinearMap
      have hz : ∀ y, f y = z ⬝ᵥ y := hz
      have h3 := hy (z - u • l) fun i => by
        have := h2 (q i) (subset_convexHull ℝ _ ⟨i, rfl⟩)
        rw [hz, dotProduct_smul, smul_eq_mul, inv_mul_eq_div, lt_div_iff₀ (hl i)] at this
        rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]; linarith
      rw [hz, dotProduct_smul, smul_eq_mul, inv_mul_eq_div, div_lt_iff₀ h] at h1
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul] at h3; linarith
    rw [convexHull_range_eq_exists_affineCombination] at mem
    obtain ⟨s, w, w0, w1, hw⟩ := mem
    rw [Finset.affineCombination_eq_linear_combination _ _ _ w1] at hw
    refine ⟨fun i => if i ∈ s then (l ⬝ᵥ y) * (w i * (l ⬝ᵥ x i)⁻¹) else 0, fun i => ?_, ?_⟩
    · dsimp only; split_ifs with hi
      · exact mul_nonneg h.le (mul_nonneg (w0 i hi) (inv_pos.2 (hl i)).le)
      · exact le_rfl
    · have e1 : y = (l ⬝ᵥ y) • ∑ i ∈ s, w i • q i := by rw [hw, smul_smul, mul_inv_cancel₀ h.ne', one_smul]
      have e2 : (l ⬝ᵥ y) • ∑ i ∈ s, w i • q i = ∑ i, (if i ∈ s then (l ⬝ᵥ y) * (w i * (l ⬝ᵥ x i)⁻¹) else 0) • x i := by
        rw [Finset.smul_sum]
        simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
        exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, smul_smul, ← mul_assoc]
      exact e1.trans e2
  · have y0 : y = 0 := by
      have all : ∀ f : Ed n, 0 ≤ f ⬝ᵥ y := fun f => by
        have hN : ∃ N : ℝ, ∀ i, 0 ≤ (f + N • l) ⬝ᵥ x i := by
          refine ⟨∑ i, |f ⬝ᵥ x i| / (l ⬝ᵥ x i), fun i => ?_⟩
          have h1 : |f ⬝ᵥ x i| / (l ⬝ᵥ x i) ≤ ∑ i, |f ⬝ᵥ x i| / (l ⬝ᵥ x i) := Finset.single_le_sum (f := fun i => |f ⬝ᵥ x i| / (l ⬝ᵥ x i)) (fun i _ => div_nonneg (abs_nonneg _) (hl i).le) (Finset.mem_univ i)
          rw [div_le_iff₀ (hl i)] at h1
          rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
          have := neg_abs_le (f ⬝ᵥ x i); linarith
        obtain ⟨N, hN⟩ := hN
        have := hy _ hN
        rwa [add_dotProduct, smul_dotProduct, smul_eq_mul, ← h, mul_zero, add_zero] at this
      have h1 := all (-y)
      rw [neg_dotProduct] at h1
      have h2 : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun k _ => mul_self_nonneg _
      exact dotProduct_self_eq_zero.1 (le_antisymm (by linarith) h2)
    exact ⟨0, fun _ => le_rfl, by simp [y0]⟩

/-! ## 1. Cones with both descriptions -/
/-- x lists the rays, h the facet forms of one cone, each once -/
structure Dc {ι φ : Type} [Fintype ι] [Fintype φ] {n : ℕ} (x : ι → Ed n) (h : φ → Ed n) : Prop where
  nn : ∀ f i, 0 ≤ h f ⬝ᵥ x i
  px : ∃ l : Ed n, ∀ i, 0 < l ⬝ᵥ x i
  ph : ∃ l : Ed n, ∀ f, 0 < h f ⬝ᵥ l
  zf : ∀ f, ∃ i, h f ⬝ᵥ x i ≠ 0
  zx : ∀ i, ∃ f, h f ⬝ᵥ x i ≠ 0
  kf : ∀ f y, (∀ i, h f ⬝ᵥ x i = 0 → y ⬝ᵥ x i = 0) → ∃ c : ℝ, y = c • h f
  kx : ∀ i y, (∀ f, h f ⬝ᵥ x i = 0 → h f ⬝ᵥ y = 0) → ∃ c : ℝ, y = c • x i
  jf : ∀ f g, ∀ c : ℝ, h g = c • h f → g = f
  jx : ∀ i j, ∀ c : ℝ, x j = c • x i → j = i
  cx : ∀ y, (∀ f, 0 ≤ h f ⬝ᵥ y) → ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ y = ∑ i, c i • x i
  cf : ∀ g, (∀ i, 0 ≤ g ⬝ᵥ x i) → ∃ c : φ → ℝ, (∀ f, 0 ≤ c f) ∧ g = ∑ f, c f • h f

/-- the same up to a linear isomorphism and positive factors -/
def Eqv {ι : Type} {n : ℕ} (x x' : ι → Ed n) : Prop := ∃ (g : Ed n ≃ₗ[ℝ] Ed n) (k : ι → ℝ), ∀ i, 0 < k i ∧ x' i = k i • g (x i)

/-- the points w belong to the vectors x: an affine chart -/
def Cht {ι : Type} {d : ℕ} (x : ι → Ed (d + 1)) (w : ι → Fin d → ℝ) : Prop := ∃ (T : Eh d ≃ₗ[ℝ] Ed (d + 1)) (c : ι → ℝ), ∀ i, 0 < c i ∧ T (hom w i) = c i • x i

theorem Eqv.symm {ι : Type} {n : ℕ} {x x' : ι → Ed n} (h : Eqv x x') : Eqv x' x := by
  obtain ⟨g, k, hg⟩ := h
  refine ⟨g.symm, fun i => (k i)⁻¹, fun i => ⟨inv_pos.2 (hg i).1, ?_⟩⟩
  rw [(hg i).2, map_smul, LinearEquiv.symm_apply_apply, smul_smul, inv_mul_cancel₀ (hg i).1.ne', one_smul]

theorem Eqv.trans {ι : Type} {n : ℕ} {x x' x'' : ι → Ed n} (h : Eqv x x') (h' : Eqv x' x'') : Eqv x x'' := by
  obtain ⟨g, k, hg⟩ := h
  obtain ⟨g', k', hg'⟩ := h'
  exact ⟨g.trans g', fun i => k' i * k i, fun i => ⟨mul_pos (hg' i).1 (hg i).1, by rw [(hg' i).2, (hg i).2, map_smul, smul_smul]; rfl⟩⟩

section

variable {ι φ : Type} [Fintype ι] [Fintype φ] {n : ℕ} {x x' : ι → Ed n} {h h' : φ → Ed n}

theorem Dc.sep (p : Dc x h) (H : Ed n) (hH : ∀ i, H ⬝ᵥ x i = 0) : H = 0 := by
  obtain ⟨c, c0, hc⟩ := p.cf H fun i => (hH i).ge
  have all : ∀ g, c g = 0 := fun g => by
    obtain ⟨j, hj⟩ := p.zf g
    have h1 : ∑ f, c f * (h f ⬝ᵥ x j) = 0 := by
      have := hH j
      rw [hc, sum_dotProduct] at this
      simpa only [smul_dotProduct, smul_eq_mul] using this
    rw [Finset.sum_eq_zero_iff_of_nonneg fun f _ => mul_nonneg (c0 f) (p.nn f j)] at h1
    exact (mul_eq_zero.1 (h1 g (Finset.mem_univ g))).resolve_right hj
  rw [hc]; simp [all]

/-- a valid form as a combination of the facet forms, with its zeros -/
theorem Dc.val (p : Dc x h) (g : Ed n) (hg : ∀ i, 0 ≤ g ⬝ᵥ x i) : ∃ c : φ → ℝ, (∀ f, 0 ≤ c f) ∧ g = ∑ f, c f • h f ∧ ∀ i, g ⬝ᵥ x i = 0 ↔ ∀ f, c f ≠ 0 → h f ⬝ᵥ x i = 0 := by
  obtain ⟨c, c0, hc⟩ := p.cf g hg
  refine ⟨c, c0, hc, fun i => ?_⟩
  have e : g ⬝ᵥ x i = ∑ f, c f * (h f ⬝ᵥ x i) := by
    rw [hc, sum_dotProduct]; exact Finset.sum_congr rfl fun f _ => by rw [smul_dotProduct, smul_eq_mul]
  rw [e, Finset.sum_eq_zero_iff_of_nonneg fun f _ => mul_nonneg (c0 f) (p.nn f i)]
  exact ⟨fun q f hf => (mul_eq_zero.1 (q f (Finset.mem_univ f))).resolve_left hf, fun q f _ => by
    by_cases hf : c f = 0
    · rw [hf, zero_mul]
    · rw [q f hf, mul_zero]⟩

theorem Dc.zinj (p : Dc x h) {f g : φ} (e : ∀ i, h f ⬝ᵥ x i = 0 → h g ⬝ᵥ x i = 0) : g = f := by
  obtain ⟨c, hc⟩ := p.kf f (h g) e
  exact p.jf f g c hc

/-- the faces depend only on the zeros -/
theorem Dc.same (p : Dc x h) (p' : Dc x' h') (pat : ∀ f i, h' f ⬝ᵥ x' i = 0 ↔ h f ⬝ᵥ x i = 0) (Z : Set ι)
    (hZ : ∃ z : Ed n, (∀ i, 0 ≤ z ⬝ᵥ x i) ∧ Z = {i | z ⬝ᵥ x i = 0}) : ∃ z : Ed n, (∀ i, 0 ≤ z ⬝ᵥ x' i) ∧ Z = {i | z ⬝ᵥ x' i = 0} := by
  obtain ⟨z, h1, rfl⟩ := hZ
  obtain ⟨c, c0, -, h2⟩ := p.val z h1
  have e : ∀ i, (∑ f, c f • h' f) ⬝ᵥ x' i = ∑ f, c f * (h' f ⬝ᵥ x' i) := fun i => by
    rw [sum_dotProduct]; exact Finset.sum_congr rfl fun f _ => by rw [smul_dotProduct, smul_eq_mul]
  refine ⟨∑ f, c f • h' f, fun i => by rw [e]; exact Finset.sum_nonneg fun f _ => mul_nonneg (c0 f) (p'.nn f i), Set.ext fun i => ?_⟩
  show z ⬝ᵥ x i = 0 ↔ (∑ f, c f • h' f) ⬝ᵥ x' i = 0
  rw [h2, e, Finset.sum_eq_zero_iff_of_nonneg fun f _ => mul_nonneg (c0 f) (p'.nn f i)]
  exact ⟨fun q f _ => by
    by_cases hf : c f = 0
    · rw [hf, zero_mul]
    · rw [(pat f i).2 (q f hf), mul_zero], fun q f hf => (pat f i).1 ((mul_eq_zero.1 (q f (Finset.mem_univ f))).resolve_left hf)⟩

/-- the transposed map -/
theorem adj (g : Ed n ≃ₗ[ℝ] Ed n) : ∃ a : Ed n ≃ₗ[ℝ] Ed n, ∀ z y, a z ⬝ᵥ y = z ⬝ᵥ g y := by
  let M := LinearMap.toMatrix' g.toLinearMap
  have hM : ∀ y, g y = M *ᵥ y := fun y => (LinearMap.toMatrix'_mulVec g.toLinearMap y).symm
  let A : Ed n →ₗ[ℝ] Ed n := Matrix.mulVecLin Mᵀ
  have hA : ∀ z y, A z ⬝ᵥ y = z ⬝ᵥ g y := fun z y => by
    rw [hM, dotProduct_mulVec]
    show (Mᵀ *ᵥ z) ⬝ᵥ y = _
    rw [mulVec_transpose]
  have inj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have := hA z (g.symm z)
    rw [hz, zero_dotProduct, LinearEquiv.apply_symm_apply] at this
    exact dotProduct_self_eq_zero.1 this.symm
  exact ⟨LinearEquiv.ofInjectiveEndo A inj, fun z y => hA z y⟩

end

section

variable {ι φ : Type} {d : ℕ} {x x' : ι → Ed (d + 1)} {w w' : ι → Fin d → ℝ}

theorem rep' (T : Eh d ≃ₗ[ℝ] Ed (d + 1)) (f : Dual ℝ (Eh d)) : ∃ z : Ed (d + 1), ∀ p, f p = z ⬝ᵥ T p := by
  obtain ⟨z, hz⟩ := rep (f ∘ₗ T.symm.toLinearMap)
  exact ⟨z, fun p => by rw [← hz]; show f p = f (T.symm (T p)); rw [LinearEquiv.symm_apply_apply]⟩

/-- faces in terms of vectors -/
theorem Cht.face (C : Cht x w) (Z : Set ι) : PU6.IsFace w Z ↔ ∃ z : Ed (d + 1), (∀ i, 0 ≤ z ⬝ᵥ x i) ∧ Z = {i | z ⬝ᵥ x i = 0} := by
  obtain ⟨T, c, hT⟩ := C
  have hval : ∀ (z : Ed (d + 1)) i, z ⬝ᵥ T (hom w i) = c i * (z ⬝ᵥ x i) := fun z i => by rw [(hT i).2, dotProduct_smul, smul_eq_mul]
  have hnn : ∀ (z : Ed (d + 1)) i, 0 ≤ z ⬝ᵥ T (hom w i) ↔ 0 ≤ z ⬝ᵥ x i := fun z i => by rw [hval]; exact mul_nonneg_iff_of_pos_left (hT i).1
  have hzz : ∀ (z : Ed (d + 1)) i, z ⬝ᵥ T (hom w i) = 0 ↔ z ⬝ᵥ x i = 0 := fun z i => by rw [hval, mul_eq_zero, or_iff_right (hT i).1.ne']
  refine (face_iff w Z).trans ?_
  constructor
  · rintro ⟨f, h1, h2⟩
    obtain ⟨z, hz⟩ := rep' T f
    refine ⟨z, fun i => (hnn z i).1 (by rw [← hz]; exact h1 i), ?_⟩
    rw [h2]; ext i
    show f (hom w i) = 0 ↔ z ⬝ᵥ x i = 0
    rw [hz, hzz]
  · rintro ⟨z, h1, h2⟩
    refine ⟨fr z ∘ₗ T.toLinearMap, fun i => (hnn z i).2 (h1 i), ?_⟩
    rw [h2]; ext i; exact (hzz z i).symm

/-- projective equivalence in terms of vectors -/
theorem Cht.proj (C : Cht x w) (C' : Cht x' w') : PU6.IsProjIso w w' (Equiv.refl ι) ↔ Eqv x x' := by
  obtain ⟨T, c, hT⟩ := C
  obtain ⟨T', c', hT'⟩ := C'
  have a1 : ∀ i, x i = (c i)⁻¹ • T (hom w i) := fun i => by rw [(hT i).2, smul_smul, inv_mul_cancel₀ (hT i).1.ne', one_smul]
  have a2 : ∀ i, x' i = (c' i)⁻¹ • T' (hom w' i) := fun i => by rw [(hT' i).2, smul_smul, inv_mul_cancel₀ (hT' i).1.ne', one_smul]
  constructor
  · rintro ⟨g, k, hg⟩
    refine ⟨(T.symm.trans g).trans T', fun i => (c' i)⁻¹ * (k i)⁻¹ * c i, fun i => ⟨mul_pos (mul_pos (inv_pos.2 (hT' i).1) (inv_pos.2 (hg i).1)) (hT i).1, ?_⟩⟩
    have h2 : hom w' i = (k i)⁻¹ • g (hom w i) := by
      have : g (hom w i) = k i • hom w' i := (hg i).2
      rw [this, smul_smul, inv_mul_cancel₀ (hg i).1.ne', one_smul]
    have h3 : hom w i = c i • T.symm (x i) := by rw [← map_smul, ← (hT i).2, LinearEquiv.symm_apply_apply]
    show x' i = _ • T' (g (T.symm (x i)))
    rw [a2, h2, h3]
    simp only [map_smul, smul_smul]
    congr 1
    ring
  · rintro ⟨g, k, hg⟩
    refine ⟨(T.trans g).trans T'.symm, fun i => c i * (k i)⁻¹ * (c' i)⁻¹, fun i => ⟨mul_pos (mul_pos (hT i).1 (inv_pos.2 (hg i).1)) (inv_pos.2 (hT' i).1), ?_⟩⟩
    show T'.symm (g (T (hom w i))) = _ • hom w' i
    have h2 : g (x i) = (k i)⁻¹ • x' i := by rw [(hg i).2, smul_smul, inv_mul_cancel₀ (hg i).1.ne', one_smul]
    have h3 : T'.symm (x' i) = (c' i)⁻¹ • hom w' i := by rw [a2, map_smul, LinearEquiv.symm_apply_apply]
    rw [(hT i).2, map_smul, h2, map_smul, map_smul, h3, smul_smul, smul_smul]

variable [Fintype ι] [Fintype φ] {h : φ → Ed (d + 1)}

/-- the points of a cone with both descriptions are the vertices of a polytope -/
theorem Dc.poly (p : Dc x h) (C : Cht x w) : PU6.IsPolytope w := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨T, c, hT⟩ := C
    apply affine_of_span
    by_contra hne
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    obtain ⟨z, hz⟩ := rep' T f
    have : z = 0 := p.sep z fun i => by
      have h1 : f (hom w i) = 0 := hle (Submodule.subset_span ⟨i, rfl⟩)
      rw [hz, (hT i).2, dotProduct_smul, smul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left (hT i).1.ne'
    apply hf
    apply LinearMap.ext; intro q
    rw [hz, this, zero_dotProduct]; rfl
  · apply convexIndependent_of_faces
    intro j
    show PU6.IsFace _ _
    refine (C.face _).2 ⟨∑ f ∈ Finset.univ.filter (fun f => h f ⬝ᵥ x j = 0), h f, fun i => ?_, ?_⟩
    · rw [sum_dotProduct]; exact Finset.sum_nonneg fun f _ => p.nn f i
    · ext i
      rw [Set.mem_singleton_iff, Set.mem_ofPred_eq, sum_dotProduct, Finset.sum_eq_zero_iff_of_nonneg fun f _ => p.nn f i]
      constructor
      · rintro rfl f hf; exact (Finset.mem_filter.1 hf).2
      · intro hi
        obtain ⟨c, hc⟩ := p.kx j (x i) (fun f hf => hi f (by simp [hf]))
        exact p.jx j i c hc

/-- the facets are the zero sets of the forms -/
theorem Dc.facets (p : Dc x h) (C : Cht x w) (Z : Set ι) : IsFacet w Z ↔ ∃ f, {i | h f ⬝ᵥ x i = 0} = Z := by
  have Fne : ∀ f, {i | h f ⬝ᵥ x i = 0} ≠ Set.univ := fun f hf => by
    obtain ⟨i, hi⟩ := p.zf f
    have : i ∈ {i | h f ⬝ᵥ x i = 0} := by rw [hf]; trivial
    exact hi this
  constructor
  · rintro ⟨hZ, hne, hmax⟩
    obtain ⟨z, h1, h2⟩ := (C.face _).1 hZ
    obtain ⟨a, a0, ha, hz⟩ := p.val z h1
    obtain ⟨f, hf⟩ : ∃ f, a f ≠ 0 := by
      by_contra hn
      push Not at hn
      apply hne
      rw [h2, ha]
      ext i
      simp [hn]
    have hsub : Z ⊆ {i | h f ⬝ᵥ x i = 0} := fun i hi => by
      rw [h2] at hi
      exact (hz i).1 hi f hf
    rcases hmax _ ((C.face _).2 ⟨h f, p.nn f, rfl⟩) hsub with h3 | h3
    · exact ⟨f, h3⟩
    · exact absurd h3 (Fne f)
  · rintro ⟨f, rfl⟩
    refine ⟨(C.face _).2 ⟨h f, p.nn f, rfl⟩, Fne f, fun Z' hZ hs => ?_⟩
    obtain ⟨z, h1, h2⟩ := (C.face _).1 hZ
    obtain ⟨a, ha⟩ := p.kf f z (fun i hi => by have : i ∈ Z' := hs hi; rw [h2] at this; exact this)
    by_cases a0 : a = 0
    · right; rw [h2, ha, a0]; ext i; simp
    · left; rw [h2, ha]; ext i
      show (a • h f) ⬝ᵥ x i = 0 ↔ h f ⬝ᵥ x i = 0
      rw [smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right a0]

end

end PT4.Du
