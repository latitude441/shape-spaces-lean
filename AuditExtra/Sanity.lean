/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import AuditExtra.Challenge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Boundary examples for the definitions under the main statements

For each definition that a main statement uses there is an example that it accepts, and for most of them one that it must reject. All are proved. They test the definitions; they are not claims of the paper.
-/

namespace AuditExtra.Sanity

open NamelessShapes.Challenge AuditExtra.Challenge MvPolynomial

/-! ## Polytopes -/

/-- The segment `[0,1]` in `ℝ^1`. -/
def seg : Fin 2 → Fin 1 → ℝ := ![![0], ![1]]

/-- The unit square in `ℝ^2`. -/
def square : Fin 2 × Fin 2 → Fin 2 → ℝ := fun x => ![(x.1 : ℕ), (x.2 : ℕ)]

/-- The triangle with the vertices `(0,0)`, `(1,0)`, `(0,1)`. -/
def triangle : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![0, 1]]

/-- The pentagon with the vertices `(0,0)`, `(2,0)`, `(2,2)`, `(0,2)` and the tip `(1,h)`. -/
def pent (h : ℝ) : Fin 5 → Fin 2 → ℝ := ![![0, 0], ![2, 0], ![2, 2], ![0, 2], ![1, h]]

/-- The one point of `ℝ^0`. -/
def pt : Unit → Fin 0 → ℝ := fun _ => ![]

theorem isLinearMap_sum {d : ℕ} (a : Fin d → ℝ) : IsLinearMap ℝ fun y : Fin d → ℝ => ∑ k, a k * y k where
  map_add x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul c x := by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- If each point is cut off from the others by an affine function, the points are in convex position. -/
theorem convexIndependent_of_cut {V : Type} {d : ℕ} (v : V → Fin d → ℝ)
    (h : ∀ i, ∃ (b : ℝ) (a : Fin d → ℝ), b + ∑ k, a k * v i k = 0 ∧ ∀ j, j ≠ i → 0 < b + ∑ k, a k * v j k) : ConvexIndependent ℝ v := by
  intro s x hx
  by_contra hs
  obtain ⟨b, a, h0, h1⟩ := h x
  have hc := convexHull_min (s := v '' s) (t := {y | -b < ∑ k, a k * y k})
    (by rintro _ ⟨j, hj, rfl⟩; have := h1 j (fun e => hs (e ▸ hj)); show -b < _; linarith) (convex_halfSpace_gt (isLinearMap_sum a) (-b)) hx
  have hc' : -b < ∑ k, a k * v x k := hc
  linarith

theorem span_of_affineIndependent {V : Type} [Fintype V] {d : ℕ} (v : V → Fin d → ℝ) (h : AffineIndependent ℝ v) (hc : Fintype.card V = d + 1) :
    affineSpan ℝ (Set.range v) = ⊤ := by rw [h.affineSpan_eq_top_iff_card_eq_finrank_add_one]; simpa using hc

theorem isPolytope_seg : IsPolytope seg := by
  refine ⟨span_of_affineIndependent _ (affineIndependent_of_ne ℝ fun h => by simpa using congrFun h 0) (by simp), convexIndependent_of_cut _ fun i => ?_⟩
  fin_cases i
  · exact ⟨0, ![1], by simp [seg], fun j hj => by fin_cases j <;> first | exact absurd rfl hj | simp [seg]⟩
  · exact ⟨1, ![-1], by simp [seg], fun j hj => by fin_cases j <;> first | exact absurd rfl hj | simp [seg]⟩

theorem isPolytope_pt : IsPolytope pt :=
  ⟨span_of_affineIndependent _ (affineIndependent_of_subsingleton ℝ _) (by simp), convexIndependent_of_cut _ fun _ => ⟨0, 0, by simp, fun j hj => absurd (Subsingleton.elim _ _) hj⟩⟩

theorem isPolytope_triangle : IsPolytope triangle := by
  refine ⟨span_of_affineIndependent _ ?_ (by simp), convexIndependent_of_cut _ fun i => ?_⟩
  swap
  · fin_cases i
    · exact ⟨0, ![1, 1], by simp [triangle], fun j hj => by fin_cases j <;> first | exact absurd rfl hj | simp [triangle]⟩
    · exact ⟨1, ![-1, 0], by simp [triangle], fun j hj => by fin_cases j <;> first | exact absurd rfl hj | simp [triangle]⟩
    · exact ⟨1, ![0, -1], by simp [triangle], fun j hj => by fin_cases j <;> first | exact absurd rfl hj | simp [triangle]⟩
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3), Fintype.linearIndependent_iff]
  intro g hg
  have h1 := congrFun hg 0
  have h2 := congrFun hg 1
  have e : ∀ f : {x : Fin 3 // x ≠ 0} → ℝ, ∑ i, f i = f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
    intro f
    rw [show (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} by decide, Finset.sum_pair (by decide)]
  simp [triangle, Finset.sum_apply, e] at h1 h2
  rintro ⟨i, hi⟩
  fin_cases i
  · exact absurd rfl hi
  · exact h1
  · exact h2

/-- A point that is listed twice is not allowed. -/
theorem not_isPolytope_repeated : ¬ IsPolytope (![![0], ![0]] : Fin 2 → Fin 1 → ℝ) := fun h =>
  absurd (h.2.injective (show (![![0], ![0]] : Fin 2 → Fin 1 → ℝ) 0 = ![![0], ![0]] 1 from rfl)) (by decide)

/-- A point between two others is not allowed. -/
theorem not_isPolytope_midpoint : ¬ IsPolytope (![![0], ![1], ![2]] : Fin 3 → Fin 1 → ℝ) := by
  intro h
  have h1 := h.2 {0, 2} 1 (by
    have := (convex_convexHull ℝ ((![![0], ![1], ![2]] : Fin 3 → Fin 1 → ℝ) '' {0, 2})) (subset_convexHull ℝ _ ⟨0, by simp, rfl⟩) (subset_convexHull ℝ _ ⟨2, by simp, rfl⟩)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    convert this using 1
    ext k; fin_cases k; simp)
  simp at h1

/-- A segment in the plane is not a `2`-polytope. -/
theorem not_isPolytope_flat : ¬ IsPolytope (![![0, 0], ![1, 0]] : Fin 2 → Fin 2 → ℝ) := by
  intro h
  have h1 : affineSpan ℝ (Set.range (![![0, 0], ![1, 0]] : Fin 2 → Fin 2 → ℝ)) ≤ (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)).toAffineSubspace := by
    rw [affineSpan_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp
  rw [h.1] at h1
  have h2 := h1 (AffineSubspace.mem_top ℝ _ (![0, 1] : Fin 2 → ℝ))
  simp at h2

theorem isPolytope_square : IsPolytope square := by
  constructor
  · rw [eq_top_iff]
    have hp : Set.range (triangle) ⊆ Set.range square := by
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨(0, 0), by simp [square, triangle]⟩
      · exact ⟨(1, 0), by simp [square, triangle]⟩
      · exact ⟨(0, 1), by simp [square, triangle]⟩
    rw [← isPolytope_triangle.1]
    exact affineSpan_mono ℝ hp
  · refine convexIndependent_of_cut _ ?_
    rintro ⟨i, j⟩
    refine ⟨(i : ℕ) + (j : ℕ), ![1 - 2 * (i : ℕ), 1 - 2 * (j : ℕ)], ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [square, Fin.sum_univ_two]
    · rintro ⟨i', j'⟩ h
      fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> first | exact absurd rfl h | norm_num [square, Fin.sum_univ_two]

theorem isPolytope_pent {h : ℝ} (h1 : 2 < h) : IsPolytope (pent h) := by
  constructor
  · rw [eq_top_iff]
    have hp : Set.range (![![0, 0], ![2, 0], ![0, 2]] : Fin 3 → Fin 2 → ℝ) ⊆ Set.range (pent h) := by
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
    have ht : affineSpan ℝ (Set.range (![![0, 0], ![2, 0], ![0, 2]] : Fin 3 → Fin 2 → ℝ)) = ⊤ := by
      have := congrArg (AffineSubspace.map ((LinearEquiv.smulOfNeZero ℝ (Fin 2 → ℝ) 2 two_ne_zero).toLinearMap.toAffineMap)) isPolytope_triangle.1
      rw [AffineSubspace.map_span, AffineMap.map_top_of_surjective (hf := LinearEquiv.surjective _), ← Set.range_comp] at this
      rw [← this]
      congr 2
      ext i k
      fin_cases i <;> fin_cases k <;> simp [triangle]
    rw [← ht]
    exact affineSpan_mono ℝ hp
  · refine convexIndependent_of_cut _ fun i => ?_
    fin_cases i
    · refine ⟨0, ![1, 1], by simp [pent, Fin.sum_univ_two], fun j hj => ?_⟩
      fin_cases j <;> first | exact absurd rfl hj | (simp [pent, Fin.sum_univ_two]; done) | (simp [pent, Fin.sum_univ_two]; linarith)
    · refine ⟨2, ![-1, 1], by simp [pent, Fin.sum_univ_two], fun j hj => ?_⟩
      fin_cases j <;> first | exact absurd rfl hj | (simp [pent, Fin.sum_univ_two]; done) | (simp [pent, Fin.sum_univ_two]; linarith)
    · refine ⟨2 * h + 2, ![-h, -1], by simp [pent, Fin.sum_univ_two]; ring, fun j hj => ?_⟩
      fin_cases j <;> first | exact absurd rfl hj | (simp [pent, Fin.sum_univ_two]; done) | (simp [pent, Fin.sum_univ_two]; linarith)
    · refine ⟨2, ![h, -1], by simp [pent, Fin.sum_univ_two], fun j hj => ?_⟩
      fin_cases j <;> first | exact absurd rfl hj | (simp [pent, Fin.sum_univ_two]; done) | (simp [pent, Fin.sum_univ_two]; linarith)
    · refine ⟨h, ![0, -1], by simp [pent, Fin.sum_univ_two], fun j hj => ?_⟩
      fin_cases j <;> first | exact absurd rfl hj | (simp [pent, Fin.sum_univ_two]; done) | (simp [pent, Fin.sum_univ_two]; linarith)

/-! ## Faces and facets -/

theorem isFace_empty {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : IsFace v ∅ := ⟨1, 0, fun i => by simp, by ext i; simp⟩

theorem isFace_univ {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : IsFace v Set.univ := ⟨0, 0, fun i => by simp, by ext i; simp⟩

/-- All sets of vertices of a segment are faces. -/
theorem isFace_seg (Z : Set (Fin 2)) : IsFace seg Z := by
  classical
  refine ⟨if 0 ∈ Z then 0 else 1, ![(if 1 ∈ Z then 0 else 1) - (if 0 ∈ Z then 0 else 1)], fun i => ?_, ?_⟩
  · fin_cases i <;> simp [seg] <;> split_ifs <;> norm_num
  · ext i; fin_cases i <;> simp [seg]

/-- A side of the square is a face. -/
theorem isFace_side : IsFace square {(0, 0), (1, 0)} := by
  refine ⟨0, ![0, 1], fun i => by simp [square, Fin.sum_univ_two], ?_⟩
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [square, Fin.sum_univ_two]

/-- The two diagonals of the square are not faces. -/
theorem not_isFace_diagonal : ¬ IsFace square {(0, 0), (1, 1)} := by
  rintro ⟨b, a, h, e⟩
  have h1 : ((0, 0) : Fin 2 × Fin 2) ∈ ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)) := by simp
  have h2 : ((1, 1) : Fin 2 × Fin 2) ∈ ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)) := by simp
  have h3 := h (0, 1)
  have h4 := h (1, 0)
  have h5 : ((1, 0) : Fin 2 × Fin 2) ∉ ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)) := by simp
  rw [e] at h1 h2 h5
  simp [square, Fin.sum_univ_two] at h1 h2 h3 h4 h5
  exact h5 (by linarith)

theorem not_isFace_diagonal' : ¬ IsFace square {(0, 1), (1, 0)} := by
  rintro ⟨b, a, h, e⟩
  have h1 : ((0, 1) : Fin 2 × Fin 2) ∈ ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2)) := by simp
  have h2 : ((1, 0) : Fin 2 × Fin 2) ∈ ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2)) := by simp
  have h3 := h (0, 0)
  have h4 := h (1, 1)
  have h5 : ((0, 0) : Fin 2 × Fin 2) ∉ ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2)) := by simp
  rw [e] at h1 h2 h5
  simp [square, Fin.sum_univ_two] at h1 h2 h3 h4 h5
  exact h5 (by linarith)

/-- The facets of a segment are its end points; the whole segment and the empty face are none. -/
theorem isFacet_end : IsFacet seg {0} := by
  refine ⟨isFace_seg _, fun h => by have := h ▸ Set.mem_univ (1 : Fin 2); simp at this, fun Z _ h => ?_⟩
  by_cases h1 : (1 : Fin 2) ∈ Z
  · right; ext i; fin_cases i
    · simpa using h rfl
    · simpa using h1
  · left; ext i; fin_cases i
    · simpa using h rfl
    · simpa using h1

theorem not_isFacet_univ {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : ¬ IsFacet v Set.univ := fun h => h.2.1 rfl

theorem not_isFacet_empty : ¬ IsFacet seg ∅ := fun h => by
  rcases h.2.2 {0} (isFace_seg _) (Set.empty_subset _) with e | e
  · exact (Set.singleton_ne_empty _) e
  · have := e ▸ Set.mem_univ (1 : Fin 2); simp at this

/-! ## Isomorphisms of face lattices, automorphisms, projective maps -/

/-- The two ends of a segment can be exchanged. -/
theorem swap_mem_Aut_seg : Equiv.swap 0 1 ∈ Aut seg := fun _ => ⟨fun _ => isFace_seg _, fun _ => isFace_seg _⟩

/-- Two vertices of the square cannot be exchanged if the two others stay. -/
theorem swap_not_mem_Aut_square : Equiv.swap ((0, 0) : Fin 2 × Fin 2) (0, 1) ∉ Aut square := fun h => by
  have h1 := (h {(0, 0), (1, 0)}).1 isFace_side
  rw [Set.image_pair, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at h1
  exact not_isFace_diagonal' h1

/-- The reversal of the segment is an isomorphism; the square and its bad exchange give none. -/
theorem isCombIso_swap : IsCombIso seg seg (Equiv.swap 0 1) := swap_mem_Aut_seg

theorem not_isCombIso_square : ¬ IsCombIso square square (Equiv.swap (0, 0) (0, 1)) := swap_not_mem_Aut_square

/-- `[0,1]` and `[0,2]` are projectively equivalent. -/
theorem isProjIso_double : IsProjIso seg (![![0], ![2]] : Fin 2 → Fin 1 → ℝ) (Equiv.refl _) := by
  refine ⟨(LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.smulOfNeZero ℝ (Fin 1 → ℝ) 2 two_ne_zero), 1, fun i => ⟨one_pos, ?_⟩⟩
  fin_cases i <;> ext <;> simp [seg]

/-- No projective map exchanges two vertices of the square and keeps the two others. -/
theorem not_isProjIso_square : ¬ IsProjIso square square (Equiv.swap (0, 0) (0, 1)) := by
  rintro ⟨g, k, h⟩
  have e : ((1, square (0, 0)) : ℝ × (Fin 2 → ℝ)) + (1, square (1, 1)) = (1, square (0, 1)) + (1, square (1, 0)) := by
    ext i
    · simp
    · fin_cases i <;> simp [square]
  have e' := congrArg g e
  rw [map_add, map_add, (h _).2, (h _).2, (h _).2, (h _).2, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at e'
  have e1 := congrFun (congrArg Prod.snd e') 1
  simp [square] at e1
  linarith [(h (0, 0)).1, (h (1, 1)).1]

/-- For an automorphism `σ` and a realization `w` there is exactly one realization `σ w`. So the clauses with `IsRenamed` are never empty. -/
theorem existsUnique_renamed {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (σ : Aut v) (w : Realization v) : ∃! w', IsRenamed (σ : Equiv.Perm V) w w' := by
  have hf : ∀ Z, IsFace (w.1 ∘ (σ : Equiv.Perm V).symm) Z ↔ IsFace w.1 ((σ : Equiv.Perm V).symm '' Z) := by
    intro Z
    constructor
    · rintro ⟨b, a, h, rfl⟩
      refine ⟨b, a, fun i => by simpa using h ((σ : Equiv.Perm V) i), ?_⟩
      ext i; simp [Equiv.image_eq_preimage_symm]
    · rintro ⟨b, a, h, e⟩
      refine ⟨b, a, fun i => h _, ?_⟩
      ext i
      have := Set.ext_iff.1 e ((σ : Equiv.Perm V).symm i)
      simpa using this
  refine ⟨⟨w.1 ∘ (σ : Equiv.Perm V).symm, ⟨?_, ?_⟩, ?_⟩, fun a => by simp, ?_⟩
  · rw [(Equiv.surjective _).range_comp]; exact w.2.1.1
  · exact w.2.1.2.comp_embedding (σ : Equiv.Perm V).symm.toEmbedding
  · intro Z
    rw [hf, Equiv.coe_refl, Set.image_id]
    have h1 := w.2.2 ((σ : Equiv.Perm V).symm '' Z)
    rw [Equiv.coe_refl, Set.image_id] at h1
    rw [← h1]
    have h2 := σ.2 ((σ : Equiv.Perm V).symm '' Z)
    rw [← Set.image_comp, Equiv.self_comp_symm, Set.image_id] at h2
    exact h2.symm
  · intro w' h
    apply Subtype.ext
    funext a
    have := h ((σ : Equiv.Perm V).symm a)
    simpa using this

/-! ## Shape spaces -/

/-- The projective map `(t, x) ↦ (t, t a + x c)` of the line. -/
noncomputable def lineMap (a c : ℝ) (hc : c ≠ 0) : (ℝ × (Fin 1 → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin 1 → ℝ)) where
  toFun z := (z.1, fun _ => z.1 * a + z.2 0 * c)
  invFun z := (z.1, fun _ => (z.2 0 - z.1 * a) / c)
  map_add' x y := by ext <;> simp; ring
  map_smul' r x := by ext <;> simp; ring
  left_inv z := by ext i <;> simp [hc]; rw [Subsingleton.elim i 0]
  right_inv z := by ext i <;> simp [hc]; rw [Subsingleton.elim i 0]

/-- The class of `v` itself is in its shape space. -/
def self {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (h : IsPolytope v) : Realization v := ⟨v, h, fun Z => by simp⟩

/-- A segment is projectively unique. -/
theorem unique_seg : IsProjectivelyUnique seg := by
  refine ⟨cls (self seg isPolytope_seg), fun c' => ?_⟩
  obtain ⟨w, rfl⟩ := Quot.exists_rep c'
  have hne : w.1 1 0 - w.1 0 0 ≠ 0 := fun h => by
    have : w.1 1 = w.1 0 := by ext i; rw [Subsingleton.elim i 0]; linarith
    exact absurd (w.2.1.2.injective this) (by decide)
  refine (Quot.sound ⟨lineMap (w.1 0 0) _ hne, 1, fun i => ⟨one_pos, ?_⟩⟩).symm
  fin_cases i <;> ext j <;> simp [lineMap, self, seg] <;> rw [Subsingleton.elim j 0]

instance : Subsingleton (ShapeSpace seg) := by
  obtain ⟨c, hc⟩ := unique_seg
  exact ⟨fun x y => (hc x).trans (hc y).symm⟩

/-- Without names a segment has one class too. -/
instance : Subsingleton (ShapeSpace₀ seg) := ⟨fun x y => by
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  obtain ⟨b, rfl⟩ := Quot.exists_rep y
  have h : ∀ w : Realization seg, (Quot.mk _ w : ShapeSpace₀ seg) = cls₀ (self seg isPolytope_seg) := fun w => by
    have hq := Subsingleton.elim (cls w) (cls (self seg isPolytope_seg))
    let f : ShapeSpace seg → ShapeSpace₀ seg := Quot.lift (fun w => cls₀ w) fun _ _ h => Quot.sound ⟨Equiv.refl _, h⟩
    exact congrArg f hq
  rw [h a, h b]⟩

theorem not_isProjIso_pent : ¬ IsProjIso (pent 3) (pent 4) (Equiv.refl _) := by
  rintro ⟨g, k, h⟩
  have e1 : ((1, pent 3 0) : ℝ × (Fin 2 → ℝ)) + (1, pent 3 2) = (1, pent 3 1) + (1, pent 3 3) := by
    ext i
    · simp
    · fin_cases i <;> simp [pent]
  have e2 : ((1, pent 3 4) : ℝ × (Fin 2 → ℝ)) + (1, pent 3 0) = (1 / 2 : ℝ) • (1, pent 3 1) + (3 / 2 : ℝ) • (1, pent 3 3) := by
    ext i
    · simp; norm_num
    · fin_cases i <;> simp [pent]
  have e1' := congrArg g e1
  have e2' := congrArg g e2
  simp only [map_add, map_smul, (h _).2] at e1' e2'
  have a0 := congrArg Prod.fst e1'
  have a1 := congrFun (congrArg Prod.snd e1') 0
  have a2 := congrFun (congrArg Prod.snd e1') 1
  have b0 := congrArg Prod.fst e2'
  have b1 := congrFun (congrArg Prod.snd e2') 0
  have b2 := congrFun (congrArg Prod.snd e2') 1
  simp [pent] at a0 a1 a2 b0 b1 b2
  linarith [(h 0).1, (h 4).1]

/-- "Equivalent with names" is an equivalence relation. -/
theorem equivalence_isProjIso {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Equivalence fun w w' : Realization v => IsProjIso w.1 w'.1 (Equiv.refl V) where
  refl w := ⟨LinearEquiv.refl ℝ _, 1, fun i => ⟨one_pos, by simp⟩⟩
  symm := by
    rintro w w' ⟨g, k, h⟩
    refine ⟨g.symm, fun i => (k i)⁻¹, fun i => ⟨inv_pos.2 (h i).1, ?_⟩⟩
    rw [LinearEquiv.symm_apply_eq, map_smul]
    have := (h i).2
    simp only [Equiv.refl_apply] at this ⊢
    rw [this, smul_smul, inv_mul_cancel₀ (h i).1.ne', one_smul]
  trans := by
    rintro w w' w'' ⟨g, k, h⟩ ⟨g', k', h'⟩
    refine ⟨g.trans g', fun i => k i * k' i, fun i => ⟨mul_pos (h i).1 (h' i).1, ?_⟩⟩
    have h1 := (h i).2
    have h2 := (h' i).2
    simp only [Equiv.refl_apply] at h1 h2 ⊢
    rw [LinearEquiv.trans_apply, h1, map_smul, h2, smul_smul]

/-- The faces of the two pentagons with the tips `(1,3)` and `(1,4)`: the empty face, the pentagon, five vertices and five sides. -/
theorem isFace_pent {h : ℝ} (hh : h = 3 ∨ h = 4) (Z : Set (Fin 5)) :
    IsFace (pent h) Z ↔ Z = ∅ ∨ Z = Set.univ ∨ Z = {0} ∨ Z = {1} ∨ Z = {2} ∨ Z = {3} ∨ Z = {4} ∨ Z = {0, 1} ∨ Z = {1, 2} ∨ Z = {2, 4} ∨ Z = {3, 4} ∨ Z = {0, 3} := by
  constructor
  · rintro ⟨b, a, hn, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P : Fin 5 → Prop, P = fun i => b + ∑ k, a k * pent h i k = 0 := ⟨_, rfl⟩
    have n0 := hn 0
    have n1 := hn 1
    have n2 := hn 2
    have n3 := hn 3
    have n4 := hn 4
    simp [pent, Fin.sum_univ_two] at n0 n1 n2 n3 n4
    have p0 : P 0 ↔ b = 0 := by simp [hP, pent, Fin.sum_univ_two]
    have p1 : P 1 ↔ b + a 0 * 2 = 0 := by simp [hP, pent, Fin.sum_univ_two]
    have p2 : P 2 ↔ b + (a 0 * 2 + a 1 * 2) = 0 := by simp [hP, pent, Fin.sum_univ_two]
    have p3 : P 3 ↔ b + a 1 * 2 = 0 := by simp [hP, pent, Fin.sum_univ_two]
    have p4 : P 4 ↔ b + (a 0 + a 1 * h) = 0 := by simp [hP, pent, Fin.sum_univ_two]
    have all : b = 0 ∧ a 0 = 0 ∧ a 1 = 0 → P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 := by
      rintro ⟨h0, h1, h2⟩; rw [p0, p1, p2, p3, p4, h0, h1, h2]; norm_num
    have q02 : P 0 → P 2 → P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 := fun x y => all (by
      rw [p0] at x; rw [p2] at y; refine ⟨by linarith, by linarith, by linarith⟩)
    have q13 : P 1 → P 3 → P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 := fun x y => all (by
      rw [p1] at x; rw [p3] at y; refine ⟨by linarith, by linarith, by linarith⟩)
    have q04 : P 0 → P 4 → P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 := fun x y => all (by
      rw [p0] at x; rw [p4] at y; rcases hh with rfl | rfl <;> refine ⟨by linarith, by linarith, by linarith⟩)
    have q14 : P 1 → P 4 → P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 := fun x y => all (by
      rw [p1] at x; rw [p4] at y; rcases hh with rfl | rfl <;> refine ⟨by linarith, by linarith, by linarith⟩)
    have q23 : P 2 → P 3 → P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 := fun x y => all (by
      rw [p2] at x; rw [p3] at y; rcases hh with rfl | rfl <;> refine ⟨by linarith, by linarith, by linarith⟩)
    have hZ : {i | b + ∑ k, a k * pent h i k = 0} = {i | P i} := by rw [hP]
    rw [hZ]
    clear hZ p0 p1 p2 p3 p4 all hP hn n0 n1 n2 n3 n4
    have e : ∀ Y : Set (Fin 5), {i | P i} = Y ↔ (P 0 ↔ 0 ∈ Y) ∧ (P 1 ↔ 1 ∈ Y) ∧ (P 2 ↔ 2 ∈ Y) ∧ (P 3 ↔ 3 ∈ Y) ∧ (P 4 ↔ 4 ∈ Y) := by
      intro Y
      constructor
      · rintro rfl; simp
      · rintro ⟨h0, h1, h2, h3, h4⟩; ext i; fin_cases i <;> assumption
    simp only [e]
    by_cases c0 : P 0 <;> by_cases c1 : P 1 <;> by_cases c2 : P 2 <;> by_cases c3 : P 3 <;> by_cases c4 : P 4 <;> simp_all
  · have mk : ∀ (b x y : ℝ) (Y : Set (Fin 5)), (0 ≤ b ∧ 0 ≤ b + x * 2 ∧ 0 ≤ b + (x * 2 + y * 2) ∧ 0 ≤ b + y * 2 ∧ 0 ≤ b + (x + y * h)) →
        ((0 ∈ Y ↔ b = 0) ∧ (1 ∈ Y ↔ b + x * 2 = 0) ∧ (2 ∈ Y ↔ b + (x * 2 + y * 2) = 0) ∧ (3 ∈ Y ↔ b + y * 2 = 0) ∧ (4 ∈ Y ↔ b + (x + y * h) = 0)) → IsFace (pent h) Y := by
      rintro b x y Y ⟨h0, h1, h2, h3, h4⟩ ⟨e0, e1, e2, e3, e4⟩
      refine ⟨b, ![x, y], fun i => ?_, ?_⟩
      · fin_cases i <;> simpa [pent, Fin.sum_univ_two]
      · ext i; fin_cases i <;> simpa [pent, Fin.sum_univ_two]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact isFace_empty _
    · exact isFace_univ _
    · refine mk 0 1 1 _ ?_ ?_ <;> rcases hh with rfl | rfl <;> norm_num
    · refine mk 2 (-1) 1 _ ?_ ?_ <;> rcases hh with rfl | rfl <;> norm_num
    · refine mk (2 * h + 2) (-h) (-1) _ ?_ ?_ <;> rcases hh with rfl | rfl <;> norm_num
    · refine mk 2 h (-1) _ ?_ ?_ <;> rcases hh with rfl | rfl <;> norm_num
    · refine mk h 0 (-1) _ ?_ ?_ <;> rcases hh with rfl | rfl <;> norm_num
    · refine mk 0 0 1 _ ?_ ?_ <;> rcases hh with rfl | rfl <;> norm_num
    · refine mk 2 (-1) 0 _ ?_ ?_ <;> rcases hh with rfl | rfl <;> norm_num
    · refine mk (2 * h - 2) (-(h - 2)) (-1) _ ?_ ?_ <;> rcases hh with rfl | rfl <;> norm_num
    · refine mk 2 (h - 2) (-1) _ ?_ ?_ <;> rcases hh with rfl | rfl <;> norm_num
    · refine mk 0 1 0 _ ?_ ?_ <;> rcases hh with rfl | rfl <;> norm_num

/-- The pentagon with the tip `(1,4)` as a realization of the pentagon with the tip `(1,3)`. -/
def pentOther : Realization (pent 3) :=
  ⟨pent 4, isPolytope_pent (by norm_num), fun Z => by rw [Equiv.coe_refl, Set.image_id, isFace_pent (.inl rfl), isFace_pent (.inr rfl)]⟩

/-- A pentagon is not projectively unique: the two pentagons have different classes. So the shape space does not collapse to a point. -/
theorem pent_classes : cls (self (pent 3) (isPolytope_pent (by norm_num))) ≠ cls pentOther := fun h =>
  not_isProjIso_pent ((equivalence_isProjIso (pent 3)).eqvGen_iff.1 (Quot.eqvGen_exact h))

theorem not_unique_pent : ¬ IsProjectivelyUnique (pent 3) := fun ⟨_, hc⟩ => pent_classes ((hc _).trans (hc _).symm)

/-- The rotation of the names of the pentagon: `0 → 1 → 2 → 4 → 3 → 0`. -/
def rot : Equiv.Perm (Fin 5) where
  toFun := ![1, 2, 4, 0, 3]
  invFun := ![3, 0, 1, 4, 2]
  left_inv := by decide
  right_inv := by decide

theorem rot_mem_Aut : rot ∈ Aut (pent 3) := by
  have hf : ∀ Z, IsFace (pent 3) Z → IsFace (pent 3) (rot '' Z) := by
    intro Z h
    rw [isFace_pent (.inl rfl)] at h ⊢
    have e0 : rot 0 = 1 := rfl
    have e1 : rot 1 = 2 := rfl
    have e2 : rot 2 = 4 := rfl
    have e3 : rot 3 = 0 := rfl
    have e4 : rot 4 = 3 := rfl
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · right; left; simp
    all_goals simp only [Set.image_singleton, Set.image_pair, e0, e1, e2, e3, e4]
    all_goals simp [Set.pair_comm]
  intro Z
  refine ⟨hf Z, fun h => ?_⟩
  have h5 := hf _ (hf _ (hf _ (hf _ h)))
  have e : ∀ i, rot (rot (rot (rot (rot i)))) = i := by decide
  simpa only [Set.image_image, e, Set.image_id'] using h5

/-- Two classes with names can be one class without names: the pentagon and the same pentagon with rotated names. -/
theorem names_matter : ∃ w w' : Realization (pent 3), cls w ≠ cls w' ∧ cls₀ w = cls₀ w' := by
  let w := self (pent 3) (isPolytope_pent (by norm_num))
  obtain ⟨w', hw, -⟩ := existsUnique_renamed ⟨rot, rot_mem_Aut⟩ w
  have h1 : w'.1 1 = pent 3 0 := hw 0
  have h2 : w'.1 2 = pent 3 1 := hw 1
  have h4 : w'.1 4 = pent 3 2 := hw 2
  have h0 : w'.1 0 = pent 3 3 := hw 3
  have h3 : w'.1 3 = pent 3 4 := hw 4
  refine ⟨w, w', fun h => ?_, Quot.sound ⟨rot, LinearEquiv.refl ℝ _, 1, fun i => ⟨one_pos, ?_⟩⟩⟩
  · obtain ⟨g, k, hg⟩ := (equivalence_isProjIso (pent 3)).eqvGen_iff.1 (Quot.eqvGen_exact h)
    have e1 : ((1, pent 3 0) : ℝ × (Fin 2 → ℝ)) + (1, pent 3 2) = (1, pent 3 1) + (1, pent 3 3) := by
      ext i
      · simp
      · fin_cases i <;> simp [pent]
    have e2 : ((1, pent 3 4) : ℝ × (Fin 2 → ℝ)) + (1, pent 3 0) = (1 / 2 : ℝ) • (1, pent 3 1) + (3 / 2 : ℝ) • (1, pent 3 3) := by
      ext i
      · simp; norm_num
      · fin_cases i <;> simp [pent]
    have hg' : ∀ i, g (1, pent 3 i) = k i • ((1, w'.1 i) : ℝ × (Fin 2 → ℝ)) := fun i => (hg i).2
    have e1' := congrArg g e1
    have e2' := congrArg g e2
    simp only [map_add, map_smul, hg', h0, h1, h2, h3, h4] at e1' e2'
    have a0 := congrArg Prod.fst e1'
    have a1 := congrFun (congrArg Prod.snd e1') 0
    have a2 := congrFun (congrArg Prod.snd e1') 1
    have b0 := congrArg Prod.fst e2'
    have b1 := congrFun (congrArg Prod.snd e2') 0
    have b2 := congrFun (congrArg Prod.snd e2') 1
    simp [pent] at a0 a1 a2 b0 b1 b2
    linarith [(hg 0).1, (hg 1).1, (hg 2).1, (hg 3).1, (hg 4).1]
  · have := hw i
    simp only [LinearEquiv.refl_apply, Pi.one_apply, one_smul]
    exact congrArg (Prod.mk 1) this.symm

/-! ## Marked faces and clause (iv) of Theorem D -/

/-- An end point of a segment is a marked face with the shape of the point of `ℝ^0`. -/
theorem isMarkedFace_end : IsMarkedFace pt seg fun _ => 0 := by
  refine ⟨fun _ _ _ => rfl, isFace_seg _, (LinearMap.toSpanSingleton ℝ _ ((1, seg 0) : ℝ × (Fin 1 → ℝ))).comp (LinearMap.fst ℝ ℝ (Fin 0 → ℝ)), 1, ?_, fun _ => ⟨one_pos, by simp⟩⟩
  intro x y h
  have h1 := congrArg Prod.fst h
  simp at h1
  exact Prod.ext h1 (Subsingleton.elim _ _)

/-- A list that repeats a vertex is no marked face. -/
theorem not_isMarkedFace_repeated {r : ℕ} (F : Fin 2 → Fin r → ℝ) : ¬ IsMarkedFace F seg fun _ => 0 := fun h => absurd (h.1 (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-- A diagonal of the square is no marked face, whatever its shape. -/
theorem not_isMarkedFace_diagonal {r : ℕ} (F : Fin 2 → Fin r → ℝ) : ¬ IsMarkedFace F square ![(0, 0), (1, 1)] := fun h => not_isFace_diagonal (by
  have := h.2.1
  simp at this
  rwa [Set.pair_comm] at this)

/-- The paper says that clause (iv) is false for a simplex: here for the segment, with the projective map `x ↦ 2x/(1+x)`. -/
theorem not_vertexFixing_seg : ¬ VertexFixingIsIdentity seg := by
  intro h
  let g : (ℝ × (Fin 1 → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin 1 → ℝ)) :=
    { toFun := fun z => (z.1 + z.2 0, fun _ => 2 * z.2 0)
      invFun := fun z => (z.1 - z.2 0 / 2, fun _ => z.2 0 / 2)
      map_add' := fun x y => by ext <;> simp <;> ring
      map_smul' := fun r x => by ext <;> simp <;> ring
      left_inv := fun z => by ext i <;> simp; rw [Subsingleton.elim i 0]
      right_inv := fun z => by ext i <;> simp <;> first | ring1 | (rw [Subsingleton.elim i 0]; ring1) }
  obtain ⟨c, hc⟩ := h (self seg isPolytope_seg) g ![1, 2] (fun a => by fin_cases a <;> ext <;> simp [g, self, seg] <;> norm_num)
  have h1 := congrArg Prod.fst (hc (1, 0))
  have h2 := congrFun (congrArg Prod.snd (hc (0, fun _ => 1))) 0
  simp [g] at h1 h2
  linarith

theorem vertexFixing_pt : VertexFixingIsIdentity pt := by
  intro w g k h
  refine ⟨k (), fun z => ?_⟩
  have e : z = z.1 • ((1, w.1 ()) : ℝ × (Fin 0 → ℝ)) := Prod.ext (by simp) (Subsingleton.elim _ _)
  rw [e, map_smul, h (), smul_comm]

/-! ## Mirrors and the new statement -/

/-- `x ↦ 1 - x` on the line. -/
def flip : (Fin 1 → ℝ) →ᵃ[ℝ] (Fin 1 → ℝ) where
  toFun x := fun _ => 1 - x 0
  linear := -LinearMap.id
  map_vadd' p v := by ext i; rw [Subsingleton.elim i 0]; simp; ring

@[simp] theorem flip_apply (x : Fin 1 → ℝ) (i : Fin 1) : flip x i = 1 - x 0 := rfl

/-- An affine reflection need not fix `0`. -/
theorem isAffineReflection_flip : IsAffineReflection flip := by
  refine ⟨fun h => ?_, fun x => by ext i; rw [Subsingleton.elim i 0]; simp, -1, ![2], fun h => by simpa using congrFun h 0, fun x h => ?_⟩
  · have := congrFun (congrArg (fun T : (Fin 1 → ℝ) →ᵃ[ℝ] (Fin 1 → ℝ) => T 0) h) 0
    simp [flip] at this
  · ext i
    rw [Subsingleton.elim i 0]
    simp [flip] at h ⊢
    linarith

theorem not_isAffineReflection_id {d : ℕ} : ¬ IsAffineReflection (AffineMap.id ℝ (Fin d → ℝ)) := fun h => h.1 rfl

/-- The half-turn `x ↦ -x` of the plane is no affine reflection. -/
theorem not_isAffineReflection_halfTurn : ¬ IsAffineReflection (-AffineMap.id ℝ (Fin 2 → ℝ)) := by
  rintro ⟨-, -, b, a, ha, h⟩
  have hz : ∀ x : Fin 2 → ℝ, b + ∑ k, a k * x k = 0 → x = 0 := fun x hx => by
    have := h x hx
    ext i
    have := congrFun this i
    simp at this
    simp; linarith
  have hn : a 0 * a 0 + a 1 * a 1 ≠ 0 := fun e => ha (by
    ext i; fin_cases i <;> simp <;> nlinarith [mul_self_nonneg (a 0), mul_self_nonneg (a 1)])
  have hb : b * (a 0 * a 0 + a 1 * a 1) / (a 0 * a 0 + a 1 * a 1) = b := mul_div_cancel_right₀ _ hn
  have h1 := hz ![-b * a 0 / (a 0 * a 0 + a 1 * a 1), -b * a 1 / (a 0 * a 0 + a 1 * a 1)] (by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination -hb)
  have h2 := hz ![-b * a 0 / (a 0 * a 0 + a 1 * a 1) - a 1, -b * a 1 / (a 0 * a 0 + a 1 * a 1) + a 0] (by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination -hb)
  have e0 := congrFun h1 0
  have e1 := congrFun h1 1
  have e2 := congrFun h2 0
  have e3 := congrFun h2 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at e0 e1 e2 e3
  apply ha
  ext i
  fin_cases i <;> simp <;> linarith

/-- The hypothesis of Theorem 8.9 holds for the segment (in dimension 1). -/
theorem hasMirror_seg : HasMirrorInCompactComponent seg := by
  refine ⟨self seg isPolytope_seg, flip, isAffineReflection_flip, ?_, Set.subsingleton_of_subsingleton.isCompact⟩
  ext y
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨1, by ext i; rw [Subsingleton.elim i 0]; simp [self, seg]⟩
    · exact ⟨0, by ext i; rw [Subsingleton.elim i 0]; simp [self, seg]⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨1, by ext i; rw [Subsingleton.elim i 0]; simp [self, seg]⟩
    · exact ⟨0, by ext i; rw [Subsingleton.elim i 0]; simp [self, seg]⟩

/-- The vertex `(1, 2)` of the product of two triangles is `(1, 0, 0, 1)`. -/
theorem planeProduct_value : planeProduct triangle triangle (1, 2) = ![1, 0, 0, 1] := by
  ext i; fin_cases i <;> simp [planeProduct, triangle]

/-! ## Reflections in `O(d)` -/

/-- On the line `x ↦ -x` is a reflection. -/
theorem isReflection_neg : IsReflection (d := 1) (LinearIsometryEquiv.neg ℝ) := by
  refine ⟨EuclideanSpace.single 0 1, by simp, ?_⟩
  have h : (Submodule.span ℝ {(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))}) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [Submodule.mem_span_singleton]
    exact ⟨x 0, by ext i; rw [Subsingleton.elim i 0]; simp⟩
  simp only [h, Submodule.top_orthogonal_eq_bot]
  exact Submodule.reflection_bot.symm

theorem eq_zero_of_eq_neg {E : Type} [AddCommGroup E] [Module ℝ E] {x : E} (h : x = -x) : x = 0 := by
  have h2 : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel x
  simpa using h2

theorem not_isReflection_one {d : ℕ} : ¬ IsReflection (1 : O d) := by
  rintro ⟨a, ha, h⟩
  have h1 := Submodule.reflection_orthogonalComplement_singleton_eq_neg (𝕜 := ℝ) a
  rw [← h] at h1
  exact ha (eq_zero_of_eq_neg h1)

/-- The half-turn of the plane is no reflection. -/
theorem not_isReflection_halfTurn : ¬ IsReflection (d := 2) (LinearIsometryEquiv.neg ℝ) := by
  rintro ⟨a, ha, h⟩
  have h1 : point ![-a 1, a 0] ∈ (Submodule.span ℝ {a})ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    ring
  have h2 := Submodule.reflection_mem_subspace_eq_self h1
  rw [← h] at h2
  have h3 := eq_zero_of_eq_neg (E := EuclideanSpace ℝ (Fin 2)) h2.symm
  have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h3
  have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h3
  simp at e0 e1
  exact ha (by ext i; fin_cases i <;> simp [e0, e1])

/-! ## Complexes -/

/-- The empty complex is allowed, and its space is empty. -/
theorem isComplex_empty {ι : Type} : IsComplex (∅ : Set (Finset ι)) := fun _ h => h.elim

theorem space_empty {ι : Type} [Fintype ι] : space (∅ : Set (Finset ι)) = ∅ := by ext x; simp [space]

/-- The full simplex. -/
theorem isComplex_simplex {ι : Type} : IsComplex {F : Finset ι | F.Nonempty} := fun _ h => ⟨h, fun _ _ h' => h'⟩

theorem space_simplex {ι : Type} [Fintype ι] : space {F : Finset ι | F.Nonempty} = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by
  classical
  ext x
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · refine fun h => ⟨h.1, h.2, Finset.univ.filter fun i => x i ≠ 0, ?_, fun i => by simp⟩
    by_contra hn
    have h0 : ∀ i, x i = 0 := fun i => by
      by_contra hi
      exact hn ⟨i, by simp [hi]⟩
    have := h.2
    simp [h0] at this

/-- A segment without its end points is no complex. -/
theorem not_isComplex_open : ¬ IsComplex ({{0, 1}} : Set (Finset (Fin 2))) := fun h => by
  have := (h {0, 1} rfl).2 {0} (by simp) (by simp)
  have h1 : ({0} : Finset (Fin 2)) = {0, 1} := this
  exact absurd h1 (by decide)

/-- The middle of the segment is not in the space of its two end points. -/
theorem midpoint_not_mem : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∉ space ({{0}, {1}} : Set (Finset (Fin 2))) := by
  rintro ⟨-, -, F, hF, h⟩
  have h0 := (h 0).2 (by norm_num)
  have h1 := (h 1).2 (by norm_num)
  rcases hF with rfl | rfl <;> simp at h0 h1

/-! ## Stars -/

/-- The points `0` of two legs are one point of the star. -/
theorem star_centre {m : ℕ} (i j : Fin m) : (Quot.mk _ (i, ⟨0, by simp⟩) : Star m) = Quot.mk _ (j, ⟨0, by simp⟩) := Quot.sound (.inr ⟨rfl, rfl⟩)

/-- The points `1/2` of two different legs are different. -/
theorem star_legs : (Quot.mk _ (0, ⟨1 / 2, by norm_num⟩) : Star 2) ≠ Quot.mk _ (1, ⟨1 / 2, by norm_num⟩) := fun h => by
  let f : Star 2 → ℝ := Quot.lift (fun p => if p.1 = 0 then (p.2 : ℝ) else 0) (by
    rintro ⟨i, s⟩ ⟨j, t⟩ (e | ⟨e, e'⟩)
    · rw [e]
    · simp only at e e'
      simp [e, e'])
  have := congrArg f h
  simp [f] at this

/-! ## Basic sets, basic maps, regular functions -/

/-- `{x > 0}`. -/
def pos : Set (Unit → ℝ) := {x | 0 < x ()}

theorem isBasic_pos : IsBasic pos := ⟨∅, {X ()}, by ext; simp [pos]⟩

theorem isBasic_univ {ν : Type} : IsBasic (Set.univ : Set (ν → ℝ)) := ⟨∅, ∅, by ext; simp⟩

/-- The point `√2` is a basic set: the coefficients are rational, the points need not be. -/
theorem isBasic_sqrt : IsBasic {x : Unit → ℝ | x () = √2} := by
  refine ⟨{X () ^ 2 - C 2}, {X ()}, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, map_sub, map_pow, aeval_X, algHom_C, eq_ratCast, Rat.cast_ofNat]
  constructor
  · intro h; rw [h]; exact ⟨by norm_num, by positivity⟩
  · rintro ⟨h1, h2⟩; rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) h2.le]; linarith

/-- The closed half-line `{x ≥ 0}` is no basic set. So a weak inequality is something new. -/
theorem not_isBasic_halfLine : ¬ IsBasic {x : Unit → ℝ | 0 ≤ x ()} := by
  rintro ⟨E, P, h⟩
  have hE : ∀ f ∈ E, ∀ x : Unit → ℝ, aeval x f = 0 := by
    intro f hf x
    let p : Polynomial ℝ := aeval (fun _ => Polynomial.X) f
    have hp : ∀ t : ℝ, p.eval t = aeval (fun _ : Unit => t) f := fun t => by
      have := (MvPolynomial.aeval_algebraMap_apply (A := Polynomial ℝ) (B := Polynomial ℝ) (fun _ : Unit => Polynomial.X) f)
      show (Polynomial.evalRingHom t) (aeval (fun _ => Polynomial.X) f) = _
      rw [aeval_def, aeval_def, hom_eval₂]
      congr 1
      · exact RingHom.ext_rat _ _
      · funext i; simp
    have h0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p ((Set.Ici_infinite (0 : ℝ)).mono fun t ht => by
      have : (fun _ : Unit => t) ∈ {x : Unit → ℝ | 0 ≤ x ()} := ht
      rw [h] at this
      exact (hp t).trans (this.1 f hf))
    have := hp (x ())
    rw [h0, Polynomial.eval_zero] at this
    exact this.symm
  have ho : IsOpen {x : Unit → ℝ | 0 ≤ x ()} := by
    have : {x : Unit → ℝ | 0 ≤ x ()} = ⋂ f ∈ P, {x | 0 < aeval x f} := by
      rw [h]; ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]; exact ⟨fun hx => hx.2, fun hx => ⟨fun f hf => hE f hf x, hx⟩⟩
    rw [this]
    exact isOpen_biInter_finset fun f _ => isOpen_lt continuous_const (by
      have : (fun x : Unit → ℝ => aeval x f) = fun x => eval x (map (algebraMap ℚ ℝ) f) := by funext x; rw [aeval_def, eval_map]
      rw [this]; exact MvPolynomial.continuous_eval _)
  have hc : IsOpen (Set.Ici (0 : ℝ)) := ho.preimage (f := fun t : ℝ => fun _ : Unit => t) (by fun_prop)
  have h0 : (0 : ℝ) ∈ interior (Set.Ici (0 : ℝ)) := by rw [hc.interior_eq]; exact Set.self_mem_Ici
  rw [interior_Ici] at h0
  simp at h0

/-- It is semialgebraic over `ℚ`. -/
theorem isSemialgebraic_halfLine : IsSemialgebraic {x : Unit → ℝ | 0 ≤ x ()} := by
  refine ⟨{pos, {x | x () = 0}}, by simp, ?_, ?_⟩
  · rintro B (rfl | rfl)
    · exact isBasic_pos
    · exact ⟨{X ()}, ∅, by ext; simp⟩
  · ext x
    simp only [Set.mem_ofPred_eq, Set.sUnion_insert, Set.sUnion_singleton, Set.mem_union, pos, le_iff_lt_or_eq, eq_comm]

/-- `1/x` is regular on `{x > 0}`. -/
theorem isRegular_inv : NamelessShapes.Challenge.IsRegular fun y : pos => (y.1 ())⁻¹ := ⟨1, X (), fun y => by
  have : (0 : ℝ) < y.1 () := y.2
  simp [this.ne']⟩

/-- The square root is a basic map on `{x > 0}`: the example of the paper after the definition. -/
theorem isBasicMap_sqrt : IsBasicMap fun (y : pos) (_ : Unit) => √(y.1 ()) := by
  refine ⟨continuous_pi fun _ => Real.continuous_sqrt.comp ((continuous_apply ()).comp continuous_subtype_val), Empty, inferInstance, fun _ => Empty.elim, continuous_const, {X (.inr (.inr ())) ^ 2 - X (.inl ())}, {X (.inr (.inr ()))}, ?_⟩
  ext z
  simp only [Set.mem_range, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, map_sub, map_pow, aeval_X]
  constructor
  · rintro ⟨y, rfl⟩
    have : (0 : ℝ) < y.1 () := y.2
    simp [Real.sq_sqrt this.le, Real.sqrt_pos.2 this]
  · rintro ⟨h1, h2⟩
    have h3 : z (.inl ()) = z (.inr (.inr ())) ^ 2 := by linarith
    refine ⟨⟨fun _ => z (.inl ()), by show 0 < z (.inl ()); rw [h3]; positivity⟩, ?_⟩
    funext i
    rcases i with i | i | i
    · rfl
    · exact i.elim
    · show √(z (.inl ())) = _
      rw [h3, Real.sqrt_sq h2.le]

/-- A jump is no basic map. -/
theorem not_isBasicMap_jump : ¬ IsBasicMap fun (y : (Set.univ : Set (Unit → ℝ))) (_ : Unit) => if 0 < y.1 () then (1 : ℝ) else 0 := by
  rintro ⟨h, -⟩
  have h1 : Continuous fun t : ℝ => if 0 < t then (1 : ℝ) else 0 := (continuous_apply ()).comp (h.comp (f := fun t : ℝ => (⟨fun _ => t, trivial⟩ : (Set.univ : Set (Unit → ℝ)))) (by fun_prop))
  have h2 : IsClosed (Set.Ioi (0 : ℝ)) := by
    have := isClosed_singleton.preimage h1 (t := {(1 : ℝ)})
    convert this using 1
    ext t; simp
  have h3 : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by rw [closure_Ioi]; exact Set.self_mem_Ici
  rw [h2.closure_eq] at h3
  simp at h3

/-! ## An action by basic maps, and its orbit space -/

/-- The line, with `-1` acting by the change of the sign. -/
def line : Set (Unit → ℝ) := Set.univ

instance : MulAction ℤˣ line where
  smul u y := ⟨fun i => ((u : ℤ) : ℝ) * y.1 i, trivial⟩
  one_smul y := Subtype.ext (funext fun i => by show ((1 : ℤˣ) : ℤ) * y.1 i = _; simp)
  mul_smul u u' y := Subtype.ext (funext fun i => by show (((u * u' : ℤˣ) : ℤ) : ℝ) * y.1 i = (u : ℤ) * ((u' : ℤ) * y.1 i); push_cast; ring)

theorem smul_line (u : ℤˣ) (y : line) (i : Unit) : (u • y).1 i = ((u : ℤ) : ℝ) * y.1 i := rfl

theorem actsByBasicMaps_line : ActsByBasicMaps ℤˣ line := by
  intro u
  have hc : Continuous fun y : line => ((u • y : line) : Unit → ℝ) := continuous_pi fun i => by simp only [smul_line]; exact continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)
  refine ⟨hc, Empty, inferInstance, fun _ => Empty.elim, continuous_const, {X (.inr (.inr ())) - C ((u : ℤ) : ℚ) * X (.inl ())}, ∅, ?_⟩
  ext z
  simp only [Set.mem_range, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, map_sub, map_mul, aeval_X, algHom_C, eq_ratCast, Rat.cast_intCast, Finset.notMem_empty, false_imp_iff,
    implies_true, and_true]
  constructor
  · rintro ⟨y, rfl⟩
    simp [smul_line]
  · intro h
    refine ⟨⟨fun _ => z (.inl ()), trivial⟩, ?_⟩
    funext i
    rcases i with i | i | i
    · rfl
    · exact i.elim
    · show ((u : ℤ) : ℝ) * z (.inl ()) = _
      linarith

/-- In the orbit space `1` and `-1` are one point, and `1` and `2` are two. -/
theorem orbit_eq : (Quot.mk _ (⟨fun _ => 1, trivial⟩ : line) : OrbitSpace ℤˣ line) = Quot.mk _ ⟨fun _ => -1, trivial⟩ :=
  Quot.sound ⟨-1, Subtype.ext (funext fun i => by rw [smul_line]; simp)⟩

theorem orbit_ne : (Quot.mk _ (⟨fun _ => 1, trivial⟩ : line) : OrbitSpace ℤˣ line) ≠ Quot.mk _ ⟨fun _ => 2, trivial⟩ := fun h => by
  let f : OrbitSpace ℤˣ line → ℝ := Quot.lift (fun y => |y.1 ()|) (by
    rintro y _ ⟨g, rfl⟩
    rw [smul_line, abs_mul]
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp)
  have := congrArg f h
  simp [f] at this

/-! ## The conditions (i) and (ii) of Theorem D, in the smallest case -/

instance : Subsingleton (Realization pt) := ⟨fun _ _ => Subtype.ext (funext fun _ => Subsingleton.elim _ _)⟩

/-- For the point of `ℝ^0`, its group of automorphisms and the one-point space all conditions hold. -/
theorem isEquivariant_pt : ∃ (Θ : ShapeSpace pt ≃ₜ Unit), IsEquivariant (S := Unit) (1 : Aut pt →* O 0) pt (MulEquiv.refl _) Θ fun _ => self pt isPolytope_pt := by
  have hs : Subsingleton (ShapeSpace pt) := ⟨fun x y => by
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    obtain ⟨b, rfl⟩ := Quot.exists_rep y
    rw [Subsingleton.elim a b]⟩
  let Θ : ShapeSpace pt ≃ₜ Unit :=
    { toFun := fun _ => (), invFun := fun _ => cls (self pt isPolytope_pt), left_inv := fun _ => Subsingleton.elim _ _, right_inv := fun _ => rfl
      continuous_toFun := continuous_const, continuous_invFun := continuous_const }
  exact ⟨Θ, ⟨continuous_const, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => Subsingleton.elim _ _⟩⟩

/-! ## The product of two triangles -/

/-- The product of the triangle with itself is a `4`-polytope. -/
theorem isPolytope_product : IsPolytope (planeProduct triangle triangle) := by
  constructor
  · rw [eq_top_iff]
    intro x _
    have hm : ∀ a, planeProduct triangle triangle a ∈ affineSpan ℝ (Set.range (planeProduct triangle triangle)) := fun a => subset_affineSpan ℝ _ ⟨a, rfl⟩
    have h0 : planeProduct triangle triangle (0, 0) = 0 := by ext i; fin_cases i <;> simp [planeProduct, triangle]
    have hz : (0 : Fin 4 → ℝ) ∈ affineSpan ℝ (Set.range (planeProduct triangle triangle)) := h0 ▸ hm (0, 0)
    have hd : ∀ a, planeProduct triangle triangle a ∈ (affineSpan ℝ (Set.range (planeProduct triangle triangle))).direction := fun a => by
      simpa using AffineSubspace.vsub_mem_direction (hm a) hz
    have e : x = x 0 • planeProduct triangle triangle (1, 0) + x 1 • planeProduct triangle triangle (2, 0) + x 2 • planeProduct triangle triangle (0, 1) +
        x 3 • planeProduct triangle triangle (0, 2) := by
      ext i; fin_cases i <;> simp [planeProduct, triangle]
    have hx : x ∈ (affineSpan ℝ (Set.range (planeProduct triangle triangle))).direction := by
      rw [e]
      exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (hd _)) (Submodule.smul_mem _ _ (hd _))) (Submodule.smul_mem _ _ (hd _))) (Submodule.smul_mem _ _ (hd _))
    simpa using AffineSubspace.vadd_mem_of_mem_direction hx hz
  · refine convexIndependent_of_cut _ ?_
    have cut : ∀ i : Fin 3, ∃ b x y : ℝ, b + x * triangle i 0 + y * triangle i 1 = 0 ∧ ∀ j, j ≠ i → 0 < b + x * triangle j 0 + y * triangle j 1 := by
      intro i
      fin_cases i
      · exact ⟨0, 1, 1, by simp [triangle], fun j hj => by fin_cases j <;> first | exact absurd rfl hj | simp [triangle]⟩
      · exact ⟨1, -1, 0, by simp [triangle], fun j hj => by fin_cases j <;> first | exact absurd rfl hj | simp [triangle]⟩
      · exact ⟨1, 0, -1, by simp [triangle], fun j hj => by fin_cases j <;> first | exact absurd rfl hj | simp [triangle]⟩
    rintro ⟨i, j⟩
    obtain ⟨b, x, y, h0, h1⟩ := cut i
    obtain ⟨b', x', y', h0', h1'⟩ := cut j
    refine ⟨b + b', ![x, y, x', y'], ?_, ?_⟩
    · simp [planeProduct, Fin.sum_univ_four]; linarith
    · rintro ⟨i', j'⟩ hne
      simp [planeProduct, Fin.sum_univ_four]
      by_cases hi : i' = i
      · have hj : j' ≠ j := fun h => hne (by rw [hi, h])
        have := h1' j' hj
        rw [hi]; linarith
      · have := h1 i' hi
        by_cases hj : j' = j
        · rw [hj]; linarith
        · have := h1' j' hj; linarith

/-- An affine reflection takes its nine vertices onto themselves: it exchanges the first two coordinates. So for the last sentence of Theorem 8.9 only the compactness is left to prove here. -/
theorem mirror_product : ∃ T : (Fin 4 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ), IsAffineReflection T ∧
    T '' Set.range (planeProduct triangle triangle) = Set.range (planeProduct triangle triangle) := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := LinearMap.funLeft ℝ ℝ (Equiv.swap (0 : Fin 4) 1)
  have hL : ∀ x i, L.toAffineMap x i = x (Equiv.swap (0 : Fin 4) 1 i) := fun _ _ => rfl
  have hv : ∀ a : Fin 3 × Fin 3, L.toAffineMap (planeProduct triangle triangle a) = planeProduct triangle triangle (Equiv.swap 1 2 a.1, a.2) := by
    rintro ⟨i, j⟩
    ext k
    rw [hL]
    fin_cases i <;> fin_cases k <;> simp [planeProduct, triangle, Equiv.swap_apply_def]
  refine ⟨L.toAffineMap, ⟨fun h => ?_, fun x => by ext i; rw [hL, hL, Equiv.swap_apply_self], 0, ![1, -1, 0, 0], fun h => by simpa using congrFun h 0, fun x hx => ?_⟩, ?_⟩
  · have := congrFun (congrArg (fun T : (Fin 4 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ) => T ![1, 0, 0, 0]) h) 0
    simp [hL] at this
  · simp [Fin.sum_univ_four] at hx
    ext i
    rw [hL]
    fin_cases i <;> simp [Equiv.swap_apply_def] <;> linarith
  · ext y
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨_, (hv a).symm⟩
    · rintro ⟨a, rfl⟩; exact ⟨_, ⟨(Equiv.swap 1 2 a.1, a.2), rfl⟩, by rw [hv]; simp⟩

end AuditExtra.Sanity
