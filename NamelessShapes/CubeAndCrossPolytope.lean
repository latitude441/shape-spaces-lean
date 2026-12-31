/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.PolarAlternatives

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

After Theorem E: the cross-polytope and the cube

=== HAND PROOF
Printed (after Theorem E): "The cross-polytope has the property (ii) for the reflections in the coordinate hyperplanes, and the cube has the property (i)."

Let c > 0 and d ≥ 1. Let T_i be the reflection that changes the sign of the coordinate i.
1. `cross_polytope`. The vertices are the 2d points c e_i and -c e_i. For the vertex εc e_i the form c - εx_i is 0 there and positive at the others, so the points are in convex position, and the differences 2c e_i span the space. T_i exchanges c e_i and -c e_i and fixes the other vertices. Let a be the name of c e_i. Suppose that a facet Z contains neither a nor s(a). Let f = b + Σ a_k x_k be its form. Then b + c a_i > 0 and b - c a_i > 0, so b > 0. Replace the coefficient a_i by -b/c. The new form has the same values at the other vertices, the value 0 at c e_i and the value 2b > 0 at -c e_i. So its zeros are a proper face that contains Z and a. This contradicts the maximality of Z. So (ii) holds.
2. `cube`. The vertices are the 2^d points with all coordinates ±c. For the vertex u the form Σ (c² - u_k x_k) is 0 at u and positive at the others. T_i permutes the vertices. Let A be the set of the vertices with x_i = c; it is a face, with the form c - x_i. Let f = b + Σ a_k x_k be the form of a face that contains A. If k ≠ i, then T_k takes A to A, so f(x) - f(T_k x) = 2a_k x_k is 0 for x in A, and a_k = 0. So f = b + a_i x_i, and b + a_i c = 0. If the face contains also a vertex with x_i = -c, then b - a_i c = 0, so f = 0 and the face is the whole cube. So A is a facet. s(A) is the set of the vertices with x_i = -c. So s(A) ≠ A, and each vertex is in A or in s(A). So (i) holds.

=== FIDELITY
The cross-polytope and the cube have the vertices ±c e_i and (±c, ..., ±c), as in Section 8. w is any list of these points, each of them once. The reflections in the coordinate hyperplanes are the d maps T_i, which are affine reflections in the sense of Theorem E, and s is the permutation of the names with T_i(w_a) = w_{s(a)}. (i) and (ii) are the alternatives of Theorem E for the polytope w and s.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `cross_polytope` SAME: property (ii). `cube` SAME: property (i). Both for each dimension d ≥ 1.
-/

open Set Module

namespace NamelessShapes.Remarks

open NamelessShapes.Challenge

variable {V : Type} [Finite V] {d : ℕ}

/-- The reflection in the coordinate hyperplane `x_i = 0`. -/
noncomputable def mirrorMap (i : Fin d) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := LinearMap.id - (2 : ℝ) • (LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ).smulRight (Pi.single i 1)

theorem mirrorMap_same (i : Fin d) (x : Fin d → ℝ) : mirrorMap i x i = -x i := by
  show x i - 2 * (x i * (Pi.single i (1 : ℝ) : Fin d → ℝ) i) = _
  rw [Pi.single_eq_same]; ring

theorem mirrorMap_other {i k : Fin d} (h : k ≠ i) (x : Fin d → ℝ) : mirrorMap i x k = x k := by
  show x k - 2 * (x i * (Pi.single i (1 : ℝ) : Fin d → ℝ) k) = _
  rw [Pi.single_eq_of_ne h]; ring

theorem mirrorMap_two (i : Fin d) (x : Fin d → ℝ) : mirrorMap i (mirrorMap i x) = x := by
  funext k
  by_cases h : k = i
  · subst h; rw [mirrorMap_same, mirrorMap_same, neg_neg]
  · rw [mirrorMap_other h, mirrorMap_other h]

theorem mirrorMap_reflection (i : Fin d) : IsAffineReflection (mirrorMap i).toAffineMap := by
  refine ⟨fun h => ?_, mirrorMap_two i, 0, Pi.single i 1, fun h => by have h1 := congrFun h i; rw [Pi.single_eq_same] at h1; exact one_ne_zero h1, fun x hx => ?_⟩
  · have h1 : mirrorMap i (Pi.single i 1) i = (Pi.single i (1 : ℝ) : Fin d → ℝ) i := congrFun (congrArg (fun T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) => T (Pi.single i 1)) h) i
    rw [mirrorMap_same, Pi.single_eq_same] at h1; norm_num at h1
  · have hi : x i = 0 := by simpa [Pi.single_apply] using hx
    show mirrorMap i x = x
    funext k
    by_cases h : k = i
    · subst h; rw [mirrorMap_same, hi, neg_zero]
    · exact mirrorMap_other h x

omit [Finite V] in
/-- A reflection that permutes the points of `w` gives an automorphism. -/
theorem mirror_perm {w : V → Fin d → ℝ} (inj : Function.Injective w) (i : Fin d) (h : ∀ a, mirrorMap i (w a) ∈ range w) : ∃ s : Equiv.Perm V, (∀ a, mirrorMap i (w a) = w (s a)) ∧ s ∈ Aut w := by
  choose f hf using h
  have ff : ∀ a, f (f a) = a := fun a => inj (by rw [hf, hf, mirrorMap_two])
  let s : Equiv.Perm V := ⟨f, f, ff, ff⟩
  have hs : ∀ a, mirrorMap i (w a) = w (s a) := fun a => (hf a).symm
  refine ⟨s, hs, ?_⟩
  -- the form of a face, moved by the reflection
  have half : ∀ Z, Challenge.IsFace w Z → Challenge.IsFace w (s '' Z) := by
    rintro Z ⟨b, a, h1, rfl⟩
    have e : ∀ j, ∑ k, mirrorMap i a k * w j k = ∑ k, a k * w (s j) k := fun j => by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hs]
      by_cases h : k = i
      · subst h; rw [mirrorMap_same, mirrorMap_same]; ring
      · rw [mirrorMap_other h, mirrorMap_other h]
    refine ⟨b, mirrorMap i a, fun j => by rw [e]; exact h1 _, ?_⟩
    ext j
    show j ∈ s '' {j | b + ∑ k, a k * w j k = 0} ↔ b + ∑ k, mirrorMap i a k * w j k = 0
    rw [e]
    exact ⟨by rintro ⟨j, hj, rfl⟩; show b + ∑ k, a k * w (f (f j)) k = 0; rw [ff]; exact hj, fun h => ⟨s j, h, ff j⟩⟩
  intro Z
  refine ⟨half Z, fun h => ?_⟩
  have := half _ h
  rwa [show s '' (s '' Z) = Z by rw [← Set.image_comp, show (s ∘ s : V → V) = id from funext ff, Set.image_id]] at this

omit [Finite V] in
/-- The points whose differences contain a multiple of each unit vector span the space. -/
theorem span_top {w : V → Fin d → ℝ} (ne : (range w).Nonempty) {c : ℝ} (c0 : 0 < c) (h : ∀ i, ∃ x ∈ range w, ∃ y ∈ range w, x - y = Pi.single i (2 * c)) : affineSpan ℝ (range w) = ⊤ := by
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ ne, eq_top_iff]
  rintro x -
  have : x = ∑ i, (x i / (2 * c)) • (Pi.single i (2 * c) : Fin d → ℝ) := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, div_mul_cancel₀ _ (by linarith : 2 * c ≠ 0)]
    · intro i _ hi; rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hi), smul_zero]
    · exact fun q => absurd (Finset.mem_univ k) q
  rw [this]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  obtain ⟨x, hx, y, hy, e⟩ := h i
  rw [← e]; exact vsub_mem_vectorSpan ℝ hx hy

theorem sum_single (a : Fin d → ℝ) (i : Fin d) (c : ℝ) : ∑ k, a k * (Pi.single i c : Fin d → ℝ) k = a i * c := by
  rw [Finset.sum_eq_single i (fun k _ h => by rw [Pi.single_eq_of_ne h, mul_zero]) (fun q => absurd (Finset.mem_univ i) q), Pi.single_eq_same]

theorem mirror_single (i j : Fin d) (c : ℝ) : mirrorMap i (Pi.single j c) = if j = i then Pi.single j (-c) else Pi.single j c := by
  funext k
  by_cases h : k = i
  · subst h
    rw [mirrorMap_same]
    split_ifs with q
    · subst q; rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (Ne.symm q), neg_zero]
  · rw [mirrorMap_other h]
    split_ifs with q
    · subst q; rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
    · rfl

/-- **After Theorem E.** The cross-polytope with the vertices `±c e_i` has the property (ii) for the reflections in the coordinate hyperplanes. -/
theorem cross_polytope (hd : 1 ≤ d) {c : ℝ} (c0 : 0 < c) {w : V → Fin d → ℝ} (inj : Function.Injective w) (hR : range w = {x | ∃ i, x = Pi.single i c ∨ x = Pi.single i (-c)}) :
    Challenge.IsPolytope w ∧ ∀ i : Fin d, IsAffineReflection (mirrorMap i).toAffineMap ∧ ∃ s : Equiv.Perm V, (∀ a, mirrorMap i (w a) = w (s a)) ∧ s ∈ Aut w ∧ VertexCase w s := by
  have pt : ∀ a, ∃ i, w a = Pi.single i c ∨ w a = Pi.single i (-c) := fun a => by have : w a ∈ range w := ⟨a, rfl⟩; rwa [hR] at this
  have pl : ∀ i, (Pi.single i c : Fin d → ℝ) ∈ range w := fun i => by rw [hR]; exact ⟨i, Or.inl rfl⟩
  have mi : ∀ i, (Pi.single i (-c) : Fin d → ℝ) ∈ range w := fun i => by rw [hR]; exact ⟨i, Or.inr rfl⟩
  have nz : ∀ (i j : Fin d) (e e' : ℝ), e ≠ 0 → (Pi.single i e : Fin d → ℝ) = Pi.single j e' → i = j ∧ e = e' := fun i j e e' he h => by
    have h1 := congrFun h i
    rw [Pi.single_eq_same] at h1
    by_cases q : i = j
    · subst q; exact ⟨rfl, by rwa [Pi.single_eq_same] at h1⟩
    · rw [Pi.single_eq_of_ne q] at h1; exact absurd h1 he
  refine ⟨⟨span_top ⟨_, pl ⟨0, hd⟩⟩ c0 fun i => ⟨_, pl i, _, mi i, ?_⟩, PT4Fin.convexIndependent_of_faces w fun a => ?_⟩, fun i => ⟨mirrorMap_reflection i, ?_⟩⟩
  · rw [← Pi.single_sub]; congr 1; ring
  · -- the form `c - ε x_i`
    obtain ⟨i, e, he, ha⟩ : ∃ (i : Fin d) (e : ℝ), (e = 1 ∨ e = -1) ∧ w a = Pi.single i (e * c) := by
      obtain ⟨i, h | h⟩ := pt a
      exacts [⟨i, 1, Or.inl rfl, by rw [h, one_mul]⟩, ⟨i, -1, Or.inr rfl, by rw [h, neg_one_mul]⟩]
    have ee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
    have val : ∀ b, c + ∑ k, (Pi.single i (-e) : Fin d → ℝ) k * w b k = c - e * w b i := fun b => by
      rw [Finset.sum_eq_single i (fun k _ h => by rw [Pi.single_eq_of_ne h, zero_mul]) (fun q => absurd (Finset.mem_univ i) q), Pi.single_eq_same]; ring
    have cs : ∀ b, (b = a ∧ c - e * w b i = 0) ∨ (b ≠ a ∧ 0 < c - e * w b i) := fun b => by
      have go : ∀ (j : Fin d) (e' : ℝ), (e' = 1 ∨ e' = -1) → w b = Pi.single j (e' * c) → (b = a ∧ c - e * w b i = 0) ∨ (b ≠ a ∧ 0 < c - e * w b i) := fun j e' he' hb => by
        by_cases q : j = i
        · subst q
          have h1 : w b j = e' * c := by rw [hb, Pi.single_eq_same]
          by_cases r : e' = e
          · subst r
            exact Or.inl ⟨inj (hb.trans ha.symm), by rw [h1, ← mul_assoc, ee]; ring⟩
          · have h2 : e * e' = -1 := by
              rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> first | exact absurd rfl r | norm_num
            refine Or.inr ⟨fun h => r ?_, by rw [h1, ← mul_assoc, h2]; linarith⟩
            rw [h, ha] at hb
            exact (mul_right_cancel₀ c0.ne' (nz _ _ _ _ (by rcases he with rfl | rfl <;> simp [c0.ne']) hb).2).symm
        · have h1 : w b i = 0 := by rw [hb, Pi.single_eq_of_ne (Ne.symm q)]
          refine Or.inr ⟨fun h => q ?_, by rw [h1]; linarith⟩
          rw [h, ha] at hb
          exact (nz _ _ _ _ (by rcases he with rfl | rfl <;> simp [c0.ne']) hb).1.symm
      obtain ⟨j, h | h⟩ := pt b
      exacts [go j 1 (Or.inl rfl) (by rw [h, one_mul]), go j (-1) (Or.inr rfl) (by rw [h, neg_one_mul])]
    refine ⟨c, Pi.single i (-e), fun b => ?_, ?_⟩
    · rw [val]; rcases cs b with h | h; exacts [h.2.ge, h.2.le]
    · ext b
      rw [Set.mem_singleton_iff, Set.mem_ofPred_eq, val]
      rcases cs b with h | h
      exacts [⟨fun _ => h.2, fun _ => h.1⟩, ⟨fun q => absurd q h.1, fun q => absurd q h.2.ne'⟩]
  · obtain ⟨s, hs, sA⟩ := mirror_perm inj i fun a => by
      obtain ⟨j, h | h⟩ := pt a <;> rw [h, mirror_single] <;> split_ifs
      exacts [mi j, pl j, by rw [neg_neg]; exact pl j, mi j]
    obtain ⟨a, ha⟩ := pl i
    have hsa : w (s a) = Pi.single i (-c) := by rw [← hs, ha, mirror_single, ite_eq_left rfl]
    refine ⟨s, hs, sA, a, fun q => ?_, fun Z hZ => ?_⟩
    · rw [q, ha] at hsa
      have := (nz _ _ _ _ c0.ne' hsa).2; linarith
    · by_contra q
      push Not at q
      obtain ⟨⟨b, f, h1, hZe⟩, -, h3⟩ := hZ
      have v1 : 0 < b + f i * c := lt_of_le_of_ne (by have := h1 a; rwa [ha, sum_single] at this) fun k => q.1 (by rw [hZe]; show _ = _; rw [ha, sum_single]; exact k.symm)
      have v2 : 0 < b - f i * c := lt_of_le_of_ne (by have := h1 (s a); rw [hsa, sum_single] at this; linarith) fun k => q.2 (by rw [hZe]; show _ = _; rw [hsa, sum_single]; linarith)
      have b0 : 0 < b := by linarith
      let g : Fin d → ℝ := Function.update f i (-(b / c))
      have gi : g i = -(b / c) := Function.update_self _ _ _
      have gc : g i * c = -b := by rw [gi, neg_mul, div_mul_cancel₀ _ c0.ne']
      have go : ∀ j, j ≠ i → g j = f j := fun j hj => Function.update_of_ne hj _ _
      -- the values of the new form
      have val : ∀ t, (t = a ∧ b + ∑ k, g k * w t k = 0) ∨ (t = s a ∧ b + ∑ k, g k * w t k = 2 * b) ∨ b + ∑ k, g k * w t k = b + ∑ k, f k * w t k := fun t => by
        obtain ⟨j, h | h⟩ := pt t
        · by_cases r : j = i
          · subst r; exact Or.inl ⟨inj (h.trans ha.symm), by rw [h, sum_single, gc]; ring⟩
          · right; right; rw [h, sum_single, sum_single, go j r]
        · by_cases r : j = i
          · subst r; exact Or.inr (Or.inl ⟨inj (h.trans hsa.symm), by rw [h, sum_single, mul_neg, gc]; ring⟩)
          · right; right; rw [h, sum_single, sum_single, go j r]
      have F : Challenge.IsFace w {t | b + ∑ k, g k * w t k = 0} := ⟨b, g, fun t => by
        rcases val t with ⟨-, h⟩ | ⟨-, h⟩ | h <;> rw [h]
        · linarith
        · exact h1 t, rfl⟩
      have sub : Z ⊆ {t | b + ∑ k, g k * w t k = 0} := fun t ht => by
        have ht' : b + ∑ k, f k * w t k = 0 := by rw [hZe] at ht; exact ht
        show b + ∑ k, g k * w t k = 0
        rcases val t with ⟨h, -⟩ | ⟨h, -⟩ | h
        exacts [absurd (h ▸ ht) q.1, absurd (h ▸ ht) q.2, h.trans ht']
      rcases h3 _ F sub with e | e
      · refine q.1 (e ▸ ?_)
        show b + ∑ k, g k * w a k = 0
        rw [ha, sum_single, gc]; ring
      · have : s a ∈ {t | b + ∑ k, g k * w t k = 0} := by rw [e]; trivial
        have this : b + ∑ k, g k * w (s a) k = 0 := this
        rw [hsa, sum_single, mul_neg, gc] at this; linarith

/-- **After Theorem E.** The cube with the vertices `(±c, …, ±c)` has the property (i) for the reflections in the coordinate hyperplanes. -/
theorem cube (hd : 1 ≤ d) {c : ℝ} (c0 : 0 < c) {w : V → Fin d → ℝ} (inj : Function.Injective w) (hR : range w = {x | ∀ i, x i = c ∨ x i = -c}) :
    Challenge.IsPolytope w ∧ ∀ i : Fin d, IsAffineReflection (mirrorMap i).toAffineMap ∧ ∃ s : Equiv.Perm V, (∀ a, mirrorMap i (w a) = w (s a)) ∧ s ∈ Aut w ∧ FacetCase w s := by
  have pt : ∀ a i, w a i = c ∨ w a i = -c := fun a => by have : w a ∈ range w := ⟨a, rfl⟩; rwa [hR] at this
  have mem : ∀ x : Fin d → ℝ, (∀ i, x i = c ∨ x i = -c) → ∃ a, w a = x := fun x hx => by
    have h : x ∈ range w := by rw [hR]; exact hx
    exact h
  have fl : ∀ (i : Fin d) a, mirrorMap i (w a) ∈ range w := fun i a => mem _ fun k => by
    by_cases h : k = i
    · subst h; rw [mirrorMap_same]; rcases pt a k with q | q <;> rw [q]
      exacts [Or.inr rfl, Or.inl (neg_neg c)]
    · rw [mirrorMap_other h]; exact pt a k
  obtain ⟨o, ho⟩ := mem (fun _ => c) fun _ => Or.inl rfl
  refine ⟨⟨span_top ⟨_, o, rfl⟩ c0 fun i => ⟨w o, ⟨o, rfl⟩, _, fl i o, ?_⟩, PT4Fin.convexIndependent_of_faces w fun u => ?_⟩, fun i => ⟨mirrorMap_reflection i, ?_⟩⟩
  · funext k
    rw [Pi.sub_apply]
    by_cases h : k = i
    · subst h; rw [mirrorMap_same, Pi.single_eq_same, ho]; ring
    · rw [mirrorMap_other h, Pi.single_eq_of_ne h, sub_self]
  · -- the form `∑ (c² - u_k x_k)`
    have val : ∀ b, (∑ _k : Fin d, c ^ 2) + ∑ k, -(w u k) * w b k = ∑ k, (c ^ 2 - w u k * w b k) := fun b => by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
    have nn : ∀ b k, 0 ≤ c ^ 2 - w u k * w b k := fun b k => by
      rcases pt u k with h | h <;> rcases pt b k with h' | h' <;> rw [h, h'] <;> nlinarith [sq_nonneg c]
    refine ⟨∑ _k : Fin d, c ^ 2, fun k => -(w u k), fun b => by rw [val]; exact Finset.sum_nonneg fun k _ => nn b k, ?_⟩
    ext b
    rw [Set.mem_singleton_iff, Set.mem_ofPred_eq, val, Finset.sum_eq_zero_iff_of_nonneg fun k _ => nn b k]
    constructor
    · rintro rfl k -; rcases pt b k with h | h <;> rw [h] <;> ring
    · intro h
      refine inj (funext fun k => ?_)
      have h := h k (Finset.mem_univ k)
      have cc : 0 < c ^ 2 := by positivity
      rcases pt u k with h1 | h1 <;> rcases pt b k with h2 | h2 <;> rw [h1, h2] at h ⊢ <;> nlinarith
  · obtain ⟨s, hs, sA⟩ := mirror_perm inj i (fl i)
    have si : ∀ a, w (s a) i = -w a i := fun a => by rw [← hs, mirrorMap_same]
    have hA : Challenge.IsFacet w {a | w a i = c} := by
      have val : ∀ b, c + ∑ k, (Pi.single i (-1) : Fin d → ℝ) k * w b k = c - w b i := fun b => by
        rw [Finset.sum_eq_single i (fun k _ h => by rw [Pi.single_eq_of_ne h, zero_mul]) (fun q => absurd (Finset.mem_univ i) q), Pi.single_eq_same]; ring
      refine ⟨⟨c, Pi.single i (-1), fun b => ?_, ?_⟩, fun q => ?_, ?_⟩
      · rw [val]; rcases pt b i with h | h <;> rw [h] <;> linarith
      · ext b; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, val, sub_eq_zero]; exact eq_comm
      · have : s o ∈ {a | w a i = c} := by rw [q]; trivial
        have this : w (s o) i = c := this
        rw [si, ho] at this; linarith
      · rintro Z' ⟨b, f, h1, rfl⟩ sub
        by_cases q : ∀ a, b + ∑ k, f k * w a k = 0 → w a i = c
        · left; exact Subset.antisymm (fun a ha => q a ha) sub
        push Not at q
        obtain ⟨a, ha, ha'⟩ := q
        right
        have fk : ∀ k, k ≠ i → f k = 0 := fun k hk => by
          obtain ⟨o', ho'⟩ := fl k o
          have e1 : b + ∑ j, f j * w o j = 0 := sub (show w o i = c by rw [ho])
          have e2 : b + ∑ j, f j * w o' j = 0 := sub (show w o' i = c by rw [ho', mirrorMap_other hk.symm, ho])
          have e3 : ∑ j, f j * (w o j - w o' j) = 0 := by simp only [mul_sub, Finset.sum_sub_distrib]; linarith
          rw [Finset.sum_eq_single k (fun j _ hj => by rw [ho', mirrorMap_other hj, sub_self, mul_zero]) (fun q => absurd (Finset.mem_univ k) q), ho', mirrorMap_same, ho] at e3
          exact (mul_eq_zero.1 e3).resolve_right (by linarith : c - -c ≠ 0)
        have val' : ∀ t, b + ∑ k, f k * w t k = b + f i * w t i := fun t => by
          rw [Finset.sum_eq_single i (fun k _ h => by rw [fk k h, zero_mul]) (fun q => absurd (Finset.mem_univ i) q)]
        have e1 : b + f i * c = 0 := by have := sub (show w o i = c by rw [ho]); have this : b + ∑ k, f k * w o k = 0 := this; rwa [val', ho] at this
        have e2 : b + f i * -c = 0 := by rw [val', (pt a i).resolve_left ha'] at ha; exact ha
        have fi : f i * c = 0 := by linarith
        refine Set.eq_univ_of_forall fun t => ?_
        show b + ∑ k, f k * w t k = 0
        rw [val']; rcases pt t i with h | h <;> rw [h] <;> linarith
    refine ⟨s, hs, sA, {a | w a i = c}, hA, fun q => ?_, fun a => ?_⟩
    · have : s o ∈ s '' {a | w a i = c} := ⟨o, by show w o i = c; rw [ho], rfl⟩
      rw [q] at this
      have this : w (s o) i = c := this
      rw [si, ho] at this; linarith
    · rcases pt a i with h | h
      · exact Or.inl h
      · refine Or.inr ⟨s a, ?_, ?_⟩
        · show w (s a) i = c; rw [si, h, neg_neg]
        · exact inj (by rw [← hs, ← hs, mirrorMap_two])

end NamelessShapes.Remarks
