/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.ExampleInterval

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The star with three legs is |𝒦| - |ℒ|, where 𝒦 is the graph with the centre 0, the other vertices 1, 2, 3 and the edges {0,i}, and ℒ consists of the vertices 1, 2, 3 (proof of Theorem B(iii)). Here dim 𝒦 = 1, so the proof of Theorem A(ii) uses one weak inequality σ₂ ≥ 0, and the proof of
Theorem A(i) replaces it by z² = σ₂. This gives the basic set S of the (x, z) with
  σ₁(x) = 1,  x_F = 0 for each non-empty F not in 𝒦,  Σ x_F² > 0 (sum over the F in 𝒦 outside ℒ),  z² = σ₂(x),
and the group {1,-1} acts by the sign of z.

The points of S. The products x₁x₂, x₁x₃, x₂x₃ are 0. So σ₂ = x₀ s with s = x₁ + x₂ + x₃ = 1 - x₀, and x₀ (1 - x₀) = z² ≥ 0 gives 0 ≤ x₀ ≤ 1. Each F in 𝒦 outside ℒ contains 0, so the strict inequality gives x₀ ≠ 0. So 0 ≤ s < 1, and at most one of x₁, x₂, x₃ is not 0. For the leg i and
t = x_i in [0,1) the points are x₀ = 1 - t, x_i = t, z = ±√(t(1-t)). So S is the union of six legs, one for each i and each sign, and they have only the point t = 0, that is x₀ = 1, z = 0, in common. Each leg is a closed subset of S, and t = x_i is a continuous inverse of its parametrization.
A bijective continuous map from T₆ to S that is closed on each of the finitely many legs is a homeomorphism. In the same way |𝒦| - |ℒ|, the set of the x, is T₃.

The group. The sign change of z takes the point t of the leg (i, +) to the point t of the leg (i, -), and back. Number the legs of T₆ by 0, …, 5 around the centre so that k is (k+1, +) for k ≤ 2 and (k-2, -) for k ≥ 3; the opposite leg of k is k + 3 mod 6. So -1 exchanges opposite legs. A fixed point has z = 0, so
t = 0, and it is the centre. The projection (x, z) ↦ x takes the leg k to the leg k mod 3 of T₃, and it induces a homeomorphism from S/{1,-1} to |𝒦| - |ℒ|, with the inverse x ↦ [(x, √σ₂(x))].

The polytope. Theorem D with the group {1, diag(-1,-1,1,1)} gives a 4-polytope P with more than N vertices, an isomorphism s from {1,-1} to Aut(P) and an equivariant homeomorphism from the shape space with names to S. So P has exactly one automorphism other than the identity, and it acts by the sign of z. The shape space
without names is S/{1,-1}, so it is T₃. By Theorem B(i) with m = 3 no polytope has the shape space T₃ with names: the whole space is open in itself.

The open circles. The function T_m → [0,1) that takes the point t of each leg to t is continuous. If the points t of one leg had a limit p in T_m for t → 1, the value of this function at p would be 1.

=== FIDELITY
Printed (caption of Figure 1): "Forgetting the names of the vertices. For the 4-polytope that the proof of Theorem A gives for the star with three legs, the shape space with names is a star with six legs (left). The polytope has one automorphism other than the identity, written -1. It exchanges opposite legs, which are drawn in one line style, and
fixes only the centre. Hence the shape space without names is a star with three legs (right). The open circles are not in the spaces. By Theorem B the space on the right is the shape space of no polytope with names."
Lean: `graph`, `ends` are 𝒦 and ℒ, and `graph_star` says that |𝒦| - |ℒ| is the star with three legs. `cover` is the basic set S of the proof of Theorem A for them, written with the printed formulas. `IsProofPolytope v s Θ` says what the proof gives: v is a 4-polytope, s an isomorphism from {1,-1} to
Aut(P), Θ a homeomorphism from the shape space with names to S, and s(-1) acts by the sign of z.
`figure_one` : for each N there is such a polytope with more than N vertices; and each such polytope has the properties of `IsFigureOne`: there is exactly one automorphism σ other than the identity; Θ₆ is a homeomorphism from the shape space with names to the star with six legs; σ takes the point t of the leg k to the point t of
the opposite leg k + 3 (mod 6); it fixes a class with names if and only if this class is the centre; Θ₃ is a homeomorphism from the shape space without names to the star with three legs; and to forget the names is the map that takes the point t of the leg k to the point t of the leg k mod 3. The last clause of `figure_one`: the shape
space with names of a polytope of any dimension is not homeomorphic to the star with three legs.
`open_circles` : in a star with m legs, the points t of one leg have no limit for t → 1. `drawing_opposite` : if the leg k is drawn in the plane at the angle 30° + 60° k, as in the figure, then the opposite point is the negative of the point; so "opposite" has the meaning of the picture.
Differences: Lean says "each polytope that satisfies the conditions of the proof" in the place of "the polytope that the proof gives", because the proof makes choices. The sizes and the line styles of the drawing have no Lean statement.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `figure_one` SAME, for all mathematical sentences of the caption except the one on the open circles. `open_circles` STRONGER: it holds for each number of legs. `figure_one_of_proof` SAME; that such a polytope exists is `proof_polytope`, SAME.
`drawing_opposite` SAME; it does not say that the drawing is an embedding, and the paper does not claim it. `graph_star`, `cover_star`, `cover_basic` and `cover_orbits` SAME, for the steps of the printed proofs that the caption uses.
-/

open Set Topology

namespace NamelessShapes.Figure

open NamelessShapes.Challenge NamelessShapes.Examples

/-! ## Stars -/

/-- The point `t` of the leg `k` of the star with `m` legs. -/
def pt {m : ℕ} (k : Fin m) (t : Ico (0 : ℝ) 1) : Star m := Quot.mk _ (k, t)

/-- The number `0` of `[0,1)`. -/
def o : Ico (0 : ℝ) 1 := ⟨0, le_rfl, one_pos⟩

/-- The centre of the star with six legs. -/
def centre : Star 6 := pt 0 o

theorem pt_centre {m : ℕ} (k l : Fin m) {t : Ico (0 : ℝ) 1} (h : (t : ℝ) = 0) : pt k t = pt l o := Quot.sound (Or.inr ⟨h, rfl⟩)

/-- A map of the legs gives a map of the stars. -/
def legs {m n : ℕ} (f : Fin m → Fin n) : Star m → Star n :=
  Quot.map (fun p => (f p.1, p.2)) (by
    rintro p q (rfl | h)
    exacts [Or.inl rfl, Or.inr h])

/-- The map of the star with six legs that exchanges opposite legs: the leg `k` goes to the leg `k + 3` (mod `6`). -/
def opposite : Star 6 → Star 6 := legs fun k => k + 3

/-- The map from the star with six legs to the star with three legs that takes the leg `k` to the leg `k` (mod `3`). -/
def fold : Star 6 → Star 3 := legs ![0, 1, 2, 0, 1, 2]

/-- A space that is the union of `m` closed legs with one common point is the star with `m` legs. -/
theorem star_homeo {m : ℕ} {Y : Type} [TopologicalSpace Y] [T2Space Y] (f : Fin m → Ico (0 : ℝ) 1 → Y) (r : Fin m → Y → Ico (0 : ℝ) 1) (hf : ∀ k, Continuous (f k)) (hr : ∀ k, Continuous (r k))
    (li : ∀ k t, r k (f k t) = t) (glue : ∀ k l, f k o = f l o) (inj : ∀ k l s t, f k s = f l t → (k = l ∧ s = t) ∨ ((s : ℝ) = 0 ∧ (t : ℝ) = 0)) (surj : ∀ y, ∃ k t, f k t = y) :
    ∃ H : Star m ≃ₜ Y, ∀ k t, H (pt k t) = f k t := by
  let g : Fin m × Ico (0 : ℝ) 1 → Y := fun p => f p.1 p.2
  have gc : Continuous g := continuous_prod_of_discrete_left.2 hf
  let F : Star m → Y := Quot.lift g (by
    rintro ⟨k, s⟩ ⟨l, t⟩ (h | ⟨h, h'⟩)
    · rw [h]
    · have e : s = o := Subtype.ext h
      have e' : t = o := Subtype.ext h'
      subst e; subst e'
      exact glue k l)
  have Fc : Continuous F := continuous_quot_lift _ gc
  have Fb : Function.Bijective F := by
    constructor
    · rintro ⟨k, s⟩ ⟨l, t⟩ h
      refine Quot.sound ?_
      rcases inj k l s t h with ⟨rfl, rfl⟩ | h
      exacts [Or.inl rfl, Or.inr h]
    · intro y
      obtain ⟨k, t, h⟩ := surj y
      exact ⟨pt k t, h⟩
  have Fcl : IsClosedMap F := by
    intro C hC
    have e : F '' C = ⋃ k, f k '' {t | pt k t ∈ C} := by
      ext y
      simp only [mem_iUnion]
      constructor
      · rintro ⟨⟨k, t⟩, h, rfl⟩; exact ⟨k, t, h, rfl⟩
      · rintro ⟨k, t, h, rfl⟩; exact ⟨pt k t, h, rfl⟩
    rw [e]
    refine isClosed_iUnion_of_finite fun k => ?_
    have emb : IsClosedEmbedding (f k) := Function.LeftInverse.isClosedEmbedding (li k) (hr k) (hf k)
    exact emb.isClosedMap _ (hC.preimage (continuous_quot_mk.comp (Continuous.prodMk_right k)))
  exact ⟨(Equiv.ofBijective F Fb).toHomeomorphOfContinuousClosed Fc Fcl, fun k t => rfl⟩

/-- The open circles are not in the spaces: the points `t` of one leg of a star have no limit in the star for `t → 1`. -/
theorem open_circles {m : ℕ} (k : Fin m) (p : Star m) : ¬ Filter.Tendsto (fun t : Ico (0 : ℝ) 1 => pt k t) (Filter.comap (fun t : Ico (0 : ℝ) 1 => (t : ℝ)) (𝓝 1)) (𝓝 p) := by
  intro h
  let height : Star m → Ico (0 : ℝ) 1 := Quot.lift (fun q => q.2) (by
    rintro p q (h | ⟨h, h'⟩)
    exacts [congrArg Prod.snd h, Subtype.ext (h.trans h'.symm)])
  have hc : Continuous fun q => (height q : ℝ) := continuous_subtype_val.comp (continuous_quot_lift _ continuous_snd)
  have a : Filter.Tendsto (fun t : Ico (0 : ℝ) 1 => (t : ℝ)) (Filter.comap (fun t : Ico (0 : ℝ) 1 => (t : ℝ)) (𝓝 1)) (𝓝 (height p : ℝ)) := (hc.tendsto p).comp h
  have : (Filter.comap (fun t : Ico (0 : ℝ) 1 => (t : ℝ)) (𝓝 1)).NeBot := by
    refine mem_closure_iff_comap_neBot.1 ?_
    rw [closure_Ico zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  exact (height p).2.2.ne (tendsto_nhds_unique a Filter.tendsto_comap)

/-- The drawing on the left of the figure: the point `t` of the leg `k` is at the distance `t` from the centre, at the angle `30° + 60° k`. -/
noncomputable def drawing : Star 6 → ℂ :=
  Quot.lift (fun p => ((p.2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 6 + p.1.val * (Real.pi / 3) : ℝ) : ℂ) * Complex.I)) (by
    rintro p q (rfl | ⟨h, h'⟩)
    · rfl
    · simp only [h, h', Complex.ofReal_zero, zero_mul])

/-- In the drawing, `opposite` is the point reflection in the centre. -/
theorem drawing_opposite (p : Star 6) : drawing (opposite p) = -drawing p := by
  rcases p with ⟨k, t⟩
  show ((t : ℝ) : ℂ) * Complex.exp (((Real.pi / 6 + ((k + 3 : Fin 6)).val * (Real.pi / 3) : ℝ) : ℂ) * Complex.I) = -(((t : ℝ) : ℂ) * Complex.exp (((Real.pi / 6 + k.val * (Real.pi / 3) : ℝ) : ℂ) * Complex.I))
  rw [← mul_neg]
  congr 1
  have h : (k + 3 : Fin 6).val = k.val + 3 ∨ (k + 3 : Fin 6).val + 3 = k.val := by revert k; decide
  rcases h with h | h
  · rw [h, ← Complex.exp_add_pi_mul_I]
    congr 1; push_cast; ring
  · rw [← h, ← Complex.exp_sub_pi_mul_I]
    congr 1; push_cast; ring

/-! ## The complex, and the basic set of the proof of Theorem A -/

/-- The graph with the centre `0`, the other vertices `1`, `2`, `3` and the edges `{0,1}`, `{0,2}`, `{0,3}`. -/
def graph : Set (Finset (Fin 4)) := {F | F.Nonempty ∧ ∃ i, F ⊆ {0, i}}

/-- The vertices `1`, `2`, `3`. -/
def ends : Set (Finset (Fin 4)) := {F | ∃ i, i ≠ 0 ∧ F = {i}}

instance : DecidablePred (· ∈ graph) := fun F => inferInstanceAs (Decidable (F.Nonempty ∧ ∃ i, F ⊆ {0, i}))
instance : DecidablePred (· ∈ ends) := fun F => inferInstanceAs (Decidable (∃ i, i ≠ 0 ∧ F = {i}))

theorem graph_complex : IsComplex graph := fun _ ⟨h, i, hi⟩ => ⟨h, fun _ s n => ⟨n, i, s.trans hi⟩⟩

theorem ends_complex : IsComplex ends := by
  rintro _ ⟨i, hi, rfl⟩
  refine ⟨Finset.singleton_nonempty i, fun F s n => ⟨i, hi, ?_⟩⟩
  exact (Finset.subset_singleton_iff.1 s).resolve_left n.ne_empty

theorem ends_subset : ends ⊆ graph := by
  rintro _ ⟨i, _, rfl⟩
  exact ⟨Finset.singleton_nonempty i, i, by simp⟩

/-- The graph has dimension `1`. -/
theorem graph_card : ∀ F ∈ graph, F.card ≤ 1 + 1 := fun _ ⟨_, _, h⟩ => (Finset.card_le_card h).trans Finset.card_le_two

/-- The second elementary symmetric function. -/
def σ₂ (x : Fin 4 → ℝ) : ℝ := ∑ F ∈ Finset.powersetCard 2 Finset.univ, ∏ i ∈ F, x i

/-- The basic set in the proof of Theorem A for `|graph| - |ends|`: the `(x, z)` with `σ₁(x) = 1`, `x_F = 0` for the non-empty `F` outside the graph, `∑ x_F² > 0` for the `F` in the graph and not in `ends`, and `z² = σ₂(x)`. The coordinate `z` is `y (inr ())`. -/
def cover : Set (Fin 4 ⊕ Unit → ℝ) :=
  {y | ∑ i, y (.inl i) = 1 ∧ (∀ F : Finset (Fin 4), F.Nonempty → F ∉ graph → ∏ i ∈ F, y (.inl i) = 0) ∧
    0 < ∑ F with F ∈ graph ∧ F ∉ ends, (∏ i ∈ F, y (.inl i)) ^ 2 ∧ y (.inr ()) ^ 2 = σ₂ fun i => y (.inl i)}

theorem cover_basic : IsBasic cover := by
  classical
  refine ⟨insert (∑ i, MvPolynomial.X (.inl i) - 1) (insert (MvPolynomial.X (.inr ()) ^ 2 - ∑ F ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 4)), ∏ i ∈ F, MvPolynomial.X (.inl i))
    ((Finset.univ.filter fun F : Finset (Fin 4) => F.Nonempty ∧ F ∉ graph).image fun F => ∏ i ∈ F, MvPolynomial.X (.inl i))),
    {∑ F with F ∈ graph ∧ F ∉ ends, (∏ i ∈ F, MvPolynomial.X (.inl i)) ^ 2}, ?_⟩
  ext y
  simp only [cover, σ₂, mem_ofPred_eq, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, forall_eq_or_imp, forall_eq, forall_exists_index, and_imp, map_sub, map_sum, map_pow, map_prod, MvPolynomial.aeval_X, map_one, sub_eq_zero]
  constructor
  · rintro ⟨a, b, c, d⟩
    exact ⟨⟨a, d, fun _ F h h' e => by rw [← e, map_prod]; simpa only [MvPolynomial.aeval_X] using b F h h'⟩, c⟩
  · rintro ⟨⟨a, d, b⟩, c⟩
    exact ⟨a, fun F h h' => by simpa only [map_prod, MvPolynomial.aeval_X] using b _ F h h' rfl, c, d⟩

theorem σ₂_eq (x : Fin 4 → ℝ) : σ₂ x = x 0 * (x 1 + x 2 + x 3) + (x 1 * x 2 + x 1 * x 3 + x 2 * x 3) := by
  have h : Finset.powersetCard 2 (Finset.univ : Finset (Fin 4)) = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
  rw [σ₂, h]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
  ring

/-- The points of the basic set. -/
theorem mem_cover (y : Fin 4 ⊕ Unit → ℝ) : y ∈ cover ↔ (y (.inl 0) + y (.inl 1) + y (.inl 2) + y (.inl 3) = 1 ∧ 0 < y (.inl 0) ∧ 0 ≤ y (.inl 1) ∧ 0 ≤ y (.inl 2) ∧ 0 ≤ y (.inl 3)) ∧
    (y (.inl 1) * y (.inl 2) = 0 ∧ y (.inl 1) * y (.inl 3) = 0 ∧ y (.inl 2) * y (.inl 3) = 0) ∧ y (.inr ()) ^ 2 = y (.inl 0) * (y (.inl 1) + y (.inl 2) + y (.inl 3)) := by
  have two : ∀ F : Finset (Fin 4), F.Nonempty → F ∉ graph → ({1, 2} ⊆ F ∨ {1, 3} ⊆ F ∨ {2, 3} ⊆ F) := by decide
  have zero : ∀ F : Finset (Fin 4), F ∈ graph → F ∉ ends → 0 ∈ F := by decide
  simp only [cover, mem_ofPred_eq, σ₂_eq, Fin.sum_univ_four]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have a := h2 {1, 2} (by decide) (by decide)
    have b := h2 {1, 3} (by decide) (by decide)
    have c := h2 {2, 3} (by decide) (by decide)
    rw [Finset.prod_pair (by decide)] at a b c
    rw [a, b, c] at h4
    have h0 : y (.inl 0) ≠ 0 := fun h => by
      refine h3.ne' (Finset.sum_eq_zero fun F hF => ?_)
      have hF := (Finset.mem_filter.1 hF).2
      rw [Finset.prod_eq_zero (zero F hF.1 hF.2) h]; norm_num
    have hz := sq_nonneg (y (.inr ()))
    have hs : y (.inl 1) + y (.inl 2) + y (.inl 3) = 1 - y (.inl 0) := by linarith
    have p0 : 0 < y (.inl 0) := by
      rcases lt_or_gt_of_ne h0 with h | h
      · rw [hs] at h4; nlinarith
      · exact h
    have ps : 0 ≤ y (.inl 1) + y (.inl 2) + y (.inl 3) := by
      by_contra h
      push Not at h
      nlinarith [mul_pos_of_neg_of_neg h (neg_neg_of_pos p0)]
    refine ⟨⟨h1, p0, ?_, ?_, ?_⟩, ⟨a, b, c⟩, by linarith⟩
    · nlinarith [mul_nonneg ps ps, sq_nonneg (y (.inl 1)), sq_nonneg (y (.inl 2)), sq_nonneg (y (.inl 3)), mul_self_nonneg (y (.inl 1) - 1)]
    · nlinarith
    · nlinarith
  · rintro ⟨⟨h1, h0, -, -, -⟩, ⟨a, b, c⟩, h4⟩
    refine ⟨h1, fun F hF hn => ?_, ?_, by rw [a, b, c, h4]; ring⟩
    · have z : ∀ i j : Fin 4, i ≠ j → {i, j} ⊆ F → y (.inl i) * y (.inl j) = 0 → ∏ i ∈ F, y (.inl i) = 0 := fun i j hij s h => by
        rcases mul_eq_zero.1 h with h | h
        · exact Finset.prod_eq_zero (s (by simp)) h
        · exact Finset.prod_eq_zero (s (by simp)) h
      rcases two F hF hn with s | s | s
      exacts [z 1 2 (by decide) s a, z 1 3 (by decide) s b, z 2 3 (by decide) s c]
    · refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun F => (∏ i ∈ F, y (.inl i)) ^ 2) (fun F _ => sq_nonneg _) (Finset.mem_filter.2 ⟨Finset.mem_univ {0}, by decide⟩))
      rw [Finset.prod_singleton]; positivity

/-- The space `|graph| - |ends|` is the set of the `x` with `σ₁ = 1`, the products `x_F = 0`, `σ₂ ≥ 0` and the strict inequality; here in coordinates. -/
theorem mem_tripod (x : Fin 4 → ℝ) : x ∈ space graph \ space ends ↔ (x 0 + x 1 + x 2 + x 3 = 1 ∧ 0 < x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 3) ∧ x 1 * x 2 = 0 ∧ x 1 * x 3 = 0 ∧ x 2 * x 3 = 0 := by
  constructor
  · rintro ⟨⟨h0, h1, F, hF, s⟩, n⟩
    have zero : ∀ F : Finset (Fin 4), F ∈ graph → F ∉ ends → 0 ∈ F := by decide
    have one : ∀ F : Finset (Fin 4), F ∈ graph → (1 ∉ F ∨ 2 ∉ F) ∧ (1 ∉ F ∨ 3 ∉ F) ∧ (2 ∉ F ∨ 3 ∉ F) := by decide
    have z : ∀ i, i ∉ F → x i = 0 := fun i hi => by by_contra h; exact hi ((s i).2 h)
    have p := (s 0).1 (zero F hF fun h => n ⟨h0, h1, F, h, s⟩)
    rw [Fin.sum_univ_four] at h1
    obtain ⟨a, b, c⟩ := one F hF
    refine ⟨⟨h1, lt_of_le_of_ne (h0 0) p.symm, h0 1, h0 2, h0 3⟩, ?_, ?_, ?_⟩
    · rcases a with a | a <;> rw [z _ a] <;> simp
    · rcases b with a | a <;> rw [z _ a] <;> simp
    · rcases c with a | a <;> rw [z _ a] <;> simp
  · rintro ⟨⟨h1, h0, a, b, c⟩, p, q, r⟩
    have h : ∃ i : Fin 4, ∀ j, x j ≠ 0 → j = 0 ∨ j = i := by
      by_cases x1 : x 1 = 0
      · by_cases x2 : x 2 = 0
        · exact ⟨3, fun j hj => by fin_cases j <;> simp_all⟩
        · have x3 : x 3 = 0 := (mul_eq_zero.1 r).resolve_left x2
          exact ⟨2, fun j hj => by fin_cases j <;> simp_all⟩
      · have x2 : x 2 = 0 := (mul_eq_zero.1 p).resolve_left x1
        have x3 : x 3 = 0 := (mul_eq_zero.1 q).resolve_left x1
        exact ⟨1, fun j hj => by fin_cases j <;> simp_all⟩
    obtain ⟨i, hi⟩ := h
    have nn : ∀ j, 0 ≤ x j := fun j => by fin_cases j <;> [exact h0.le; exact a; exact b; exact c]
    refine ⟨⟨nn, by rw [Fin.sum_univ_four]; exact h1, Finset.univ.filter fun j => x j ≠ 0, ⟨⟨0, by simp [h0.ne']⟩, i, fun j hj => ?_⟩, fun j => by simp⟩, ?_⟩
    · have := hi j (Finset.mem_filter.1 hj).2
      simpa using this
    · rintro ⟨-, -, F, ⟨k, hk, rfl⟩, s⟩
      exact hk.symm (Finset.mem_singleton.1 ((s 0).2 h0.ne'))

/-- The star with three legs, as `|graph| - |ends|`. -/
abbrev Tripod : Type := (space graph \ space ends : Set (Fin 4 → ℝ))

/-- The projection `(x, z) ↦ x`. -/
def proj (y : cover) : Tripod := ⟨fun i => y.1 (.inl i), (mem_tripod _).2 ⟨((mem_cover _).1 y.2).1, ((mem_cover _).1 y.2).2.1⟩⟩

theorem proj_continuous : Continuous proj := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  exact (continuous_apply (Sum.inl i)).comp continuous_subtype_val

/-! ## The legs -/

/-- The point of the graph with the parameter `t` on the edge `{0, c}`. -/
def edge (c : Fin 4) (t : ℝ) (j : Fin 4) : ℝ := if j = 0 then 1 - t else if j = c then t else 0

theorem edge_continuous (c : Fin 4) : Continuous fun t : Ico (0 : ℝ) 1 => edge c t := by
  refine continuous_pi fun j => ?_
  unfold edge
  split_ifs <;> fun_prop

/-- The end of the leg `k` of `T₃`. -/
def c3 : Fin 3 → Fin 4 := ![1, 2, 3]
/-- The end of the image of the leg `k` of `T₆`. -/
def c6 : Fin 6 → Fin 4 := ![1, 2, 3, 1, 2, 3]
/-- The sign of `z` on the leg `k` of `T₆`. -/
def e6 : Fin 6 → ℤ := ![1, 1, 1, -1, -1, -1]

theorem edge_mem (c : Fin 4) (hc : c ≠ 0) (t : Ico (0 : ℝ) 1) : edge c t ∈ space graph \ space ends := by
  have h0 := t.2.1
  have h1 : (0 : ℝ) < 1 - t := sub_pos.2 t.2.2
  rw [mem_tripod]
  fin_cases c
  · exact absurd rfl hc
  all_goals simp [edge, h0, h1]

theorem edge_sum (c : Fin 4) (hc : c ≠ 0) (t : ℝ) : edge c t 1 + edge c t 2 + edge c t 3 = t := by
  fin_cases c
  · exact absurd rfl hc
  all_goals simp [edge]

theorem edge_inj {c c' : Fin 4} (hc : c ≠ 0) {s t : ℝ} (h : edge c s = edge c' t) : s = t ∧ (s ≠ 0 → c = c') := by
  have a := congrFun h 0
  simp only [edge, ite_true] at a
  refine ⟨by linarith, fun h0 => ?_⟩
  have b := congrFun h c
  simp only [edge, ite_eq_right hc, ite_true] at b
  by_contra n
  rw [ite_eq_right n] at b
  exact h0 b

theorem edge_surj {x : Fin 4 → ℝ} (h : x ∈ space graph \ space ends) : ∃ (k : Fin 3) (t : Ico (0 : ℝ) 1), edge (c3 k) t = x := by
  obtain ⟨⟨h1, h0, a, b, c⟩, p, q, r⟩ := (mem_tripod x).1 h
  by_cases x1 : x 1 = 0
  · by_cases x2 : x 2 = 0
    · refine ⟨2, ⟨x 3, c, by linarith⟩, funext fun j => ?_⟩
      fin_cases j <;> simp [edge, c3, x1, x2]
      linarith
    · have x3 : x 3 = 0 := (mul_eq_zero.1 r).resolve_left x2
      refine ⟨1, ⟨x 2, b, by linarith⟩, funext fun j => ?_⟩
      fin_cases j <;> simp [edge, c3, x1, x3]
      linarith
  · have x2 : x 2 = 0 := (mul_eq_zero.1 p).resolve_left x1
    have x3 : x 3 = 0 := (mul_eq_zero.1 q).resolve_left x1
    refine ⟨0, ⟨x 1, a, by linarith⟩, funext fun j => ?_⟩
    fin_cases j <;> simp [edge, c3, x2, x3]
    linarith

theorem c3_ne (k : Fin 3) : c3 k ≠ 0 := by revert k; decide
theorem c6_ne (k : Fin 6) : c6 k ≠ 0 := by revert k; decide

/-- The coordinate `x_c` on the graph, for `c ≠ 0`. -/
def coord (c : Fin 4) (hc : c ≠ 0) (x : Tripod) : Ico (0 : ℝ) 1 := ⟨x.1 c, by
  obtain ⟨⟨h1, h0, a, b, d⟩, -⟩ := (mem_tripod x.1).1 x.2
  fin_cases c
  · exact absurd rfl hc
  · exact ⟨a, show x.1 1 < 1 by linarith⟩
  · exact ⟨b, show x.1 2 < 1 by linarith⟩
  · exact ⟨d, show x.1 3 < 1 by linarith⟩⟩

theorem coord_continuous (c : Fin 4) (hc : c ≠ 0) : Continuous (coord c hc) := ((continuous_apply c).comp continuous_subtype_val).subtype_mk _

/-- `|graph| - |ends|` is the star with three legs. -/
theorem tripod_star : ∃ H : Star 3 ≃ₜ Tripod, ∀ k t, H (pt k t) = ⟨edge (c3 k) t, edge_mem _ (c3_ne k) t⟩ := by
  refine star_homeo (fun k t => ⟨edge (c3 k) t, edge_mem _ (c3_ne k) t⟩) (fun k => coord (c3 k) (c3_ne k)) (fun k => (edge_continuous _).subtype_mk _) (fun k => coord_continuous _ _) (fun k t => ?_) (fun k l => ?_)
    (fun k l s t h => ?_) fun x => ?_
  · exact Subtype.ext (by simp [coord, edge, c3_ne k])
  · refine Subtype.ext (funext fun j => ?_)
    simp [edge, o]
  · obtain ⟨a, b⟩ := edge_inj (c3_ne k) (congrArg Subtype.val h)
    by_cases h0 : (s : ℝ) = 0
    · exact Or.inr ⟨h0, a ▸ h0⟩
    · have : ∀ k l, c3 k = c3 l → k = l := by decide
      exact Or.inl ⟨this k l (b h0), Subtype.ext a⟩
  · obtain ⟨k, t, h⟩ := edge_surj x.2
    exact ⟨k, t, Subtype.ext h⟩

/-- **The star with three legs is `|graph| - |ends|`.** -/
theorem graph_star : Nonempty ((space graph \ space ends : Set (Fin 4 → ℝ)) ≃ₜ Star 3) := ⟨tripod_star.choose.symm⟩

/-- The point `t` of the leg `k` of the basic set. -/
noncomputable def leg (k : Fin 6) (t : Ico (0 : ℝ) 1) : cover :=
  ⟨Sum.elim (edge (c6 k) t) fun _ => (e6 k : ℝ) * √((1 - t) * t), by
    have h := (mem_tripod _).1 (edge_mem _ (c6_ne k) t)
    refine (mem_cover _).2 ⟨h.1, h.2, ?_⟩
    show ((e6 k : ℝ) * √((1 - t) * t)) ^ 2 = edge (c6 k) t 0 * (edge (c6 k) t 1 + edge (c6 k) t 2 + edge (c6 k) t 3)
    have e : (e6 k : ℝ) ^ 2 = 1 := by
      have : ∀ k, e6 k ^ 2 = 1 := by decide
      exact_mod_cast this k
    rw [edge_sum _ (c6_ne k), mul_pow, e, one_mul, Real.sq_sqrt (mul_nonneg (sub_pos.2 t.2.2).le t.2.1)]
    rfl⟩

theorem cover_ext {y y' : cover} (h : ∀ i, y.1 (.inl i) = y'.1 (.inl i)) (h' : y.1 (.inr ()) = y'.1 (.inr ())) : y = y' :=
  Subtype.ext (funext fun i => by rcases i with i | ⟨⟩; exacts [h i, h'])

theorem root_ne {t : Ico (0 : ℝ) 1} (h : (t : ℝ) ≠ 0) : √((1 - (t : ℝ)) * t) ≠ 0 :=
  (Real.sqrt_pos.2 (mul_pos (sub_pos.2 t.2.2) (lt_of_le_of_ne t.2.1 h.symm))).ne'

/-- The basic set of the proof is the star with six legs. -/
theorem cover_star : ∃ H : Star 6 ≃ₜ cover, ∀ k t, H (pt k t) = leg k t := by
  refine star_homeo leg (fun k y => coord (c6 k) (c6_ne k) (proj y)) (fun k => ?_) (fun k => (coord_continuous _ _).comp proj_continuous) (fun k t => ?_) (fun k l => ?_) (fun k l s t h => ?_) fun y => ?_
  · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    rcases i with i | i
    · exact (continuous_apply i).comp (edge_continuous (c6 k))
    · show Continuous fun t : Ico (0 : ℝ) 1 => (e6 k : ℝ) * √((1 - t) * t)
      fun_prop
  · refine Subtype.ext ?_
    show edge (c6 k) t (c6 k) = t
    simp [edge, c6_ne k]
  · refine cover_ext (fun j => ?_) ?_
    · show edge _ _ j = edge _ _ j
      simp [edge, o]
    · show (e6 k : ℝ) * √((1 - 0) * 0) = (e6 l : ℝ) * √((1 - 0) * 0)
      simp
  · obtain ⟨a, b⟩ := edge_inj (c6_ne k) (congrArg (fun y : cover => (proj y).1) h)
    by_cases h0 : (s : ℝ) = 0
    · exact Or.inr ⟨h0, a ▸ h0⟩
    · have st : s = t := Subtype.ext a
      subst st
      have z : (e6 k : ℝ) * √((1 - s) * s) = (e6 l : ℝ) * √((1 - s) * s) := congrArg (fun y : cover => y.1 (.inr ())) h
      have z' : e6 k = e6 l := by exact_mod_cast mul_right_cancel₀ (root_ne h0) z
      have : ∀ k l, c6 k = c6 l → e6 k = e6 l → k = l := by decide
      exact Or.inl ⟨this k l (b h0) z', rfl⟩
  · obtain ⟨k, t, h⟩ := edge_surj (proj y).2
    have hx : ∀ i, edge (c3 k) t i = y.1 (.inl i) := fun i => congrFun h i
    have hz : y.1 (.inr ()) ^ 2 = (1 - t) * t := by
      rw [((mem_cover _).1 y.2).2.2, ← hx, ← hx, ← hx, ← hx, edge_sum _ (c3_ne k)]; rfl
    have hc : ∀ k : Fin 3, c6 (k.castAdd 3) = c3 k ∧ c6 (k.natAdd 3) = c3 k ∧ e6 (k.castAdd 3) = 1 ∧ e6 (k.natAdd 3) = -1 := by decide
    obtain ⟨c1, c2, c3', c4⟩ := hc k
    rcases le_total 0 (y.1 (.inr ())) with p | p
    · refine ⟨k.castAdd 3, t, cover_ext (fun i => ?_) ?_⟩
      · show edge (c6 _) t i = _
        rw [c1]; exact hx i
      · show (e6 _ : ℝ) * √((1 - t) * t) = _
        rw [c3', ← hz, Real.sqrt_sq p]; simp
    · refine ⟨k.natAdd 3, t, cover_ext (fun i => ?_) ?_⟩
      · show edge (c6 _) t i = _
        rw [c2]; exact hx i
      · show (e6 _ : ℝ) * √((1 - t) * t) = _
        rw [c4, ← hz, Real.sqrt_sq_eq_abs, abs_of_nonpos p]; simp

/-! ## The action of `{1, -1}` -/

/-- The sign change `(x, z) ↦ (x, -z)`. -/
def turn (y : cover) : cover := ⟨Sum.elim (fun i => y.1 (.inl i)) fun _ => -y.1 (.inr ()), by
  have h := (mem_cover _).1 y.2
  refine (mem_cover _).2 ⟨h.1, h.2.1, ?_⟩
  show (-y.1 (.inr ())) ^ 2 = _
  rw [neg_sq]; exact h.2.2⟩

theorem turn_turn (y : cover) : turn (turn y) = y := cover_ext (fun _ => rfl) (neg_neg _)

/-- The group `{1, -1}` acts on the basic set by the sign of `z`. -/
@[instance_reducible] noncomputable def signs : MulAction ℤˣ cover where
  smul g y := if g = 1 then y else turn y
  one_smul y := ite_eq_left rfl
  mul_smul g h y := by
    show (if g * h = 1 then y else turn y) = if g = 1 then (if h = 1 then y else turn y) else turn (if h = 1 then y else turn y)
    rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl <;> simp [turn_turn]

attribute [local instance] signs

theorem one_signs (y : cover) : (1 : ℤˣ) • y = y := one_smul _ y
theorem neg_signs (y : cover) : (-1 : ℤˣ) • y = turn y := ite_eq_right (by decide)

theorem signs_basic : ActsByBasicMaps ℤˣ cover := fun g => by
  refine PT4.Cor.poly_basic cover_basic (fun j => if g = 1 then MvPolynomial.X j else Sum.elim (fun i => MvPolynomial.X (.inl i)) (fun _ => -MvPolynomial.X (.inr ())) j) fun y j => ?_
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [one_signs]; simp
  · rw [neg_signs]; rcases j with j | j <;> simp [turn]

/-- The space of the orbits is `|graph| - |ends|`, by `(x, z) ↦ x`. -/
theorem cover_orbits : ∃ H : OrbitSpace ℤˣ cover ≃ₜ Tripod, ∀ y : cover, H (Quot.mk _ y) = proj y := by
  have inv : ∀ y y' : cover, (∃ g : ℤˣ, g • y = y') → proj y = proj y' := by
    rintro y _ ⟨g, rfl⟩
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [one_signs]
    · rw [neg_signs]; rfl
  let r : Tripod → cover := fun x => ⟨Sum.elim x.1 fun _ => √(x.1 0 * (x.1 1 + x.1 2 + x.1 3)), by
    have h := (mem_tripod _).1 x.2
    refine (mem_cover _).2 ⟨h.1, h.2, ?_⟩
    exact Real.sq_sqrt (mul_nonneg h.1.2.1.le (add_nonneg (add_nonneg h.1.2.2.1 h.1.2.2.2.1) h.1.2.2.2.2))⟩
  have hr : Continuous r := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    rcases i with i | i
    · exact (continuous_apply i).comp continuous_subtype_val
    · show Continuous fun x : Tripod => √(x.1 0 * (x.1 1 + x.1 2 + x.1 3))
      have c : ∀ j, Continuous fun x : Tripod => x.1 j := fun j => (continuous_apply j).comp continuous_subtype_val
      exact Real.continuous_sqrt.comp ((c 0).mul (((c 1).add (c 2)).add (c 3)))
  refine ⟨{ toFun := Quot.lift proj inv, invFun := fun x => Quot.mk _ (r x), left_inv := ?_, right_inv := fun x => rfl
            continuous_toFun := continuous_quot_lift _ proj_continuous, continuous_invFun := continuous_quot_mk.comp hr }, fun y => rfl⟩
  rintro ⟨y⟩
  have h := ((mem_cover _).1 y.2).2.2
  rcases le_total 0 (y.1 (.inr ())) with h0 | h0
  · refine Quot.sound ⟨1, ?_⟩
    rw [one_signs]
    refine cover_ext (fun _ => rfl) ?_
    show √(y.1 (.inl 0) * (y.1 (.inl 1) + y.1 (.inl 2) + y.1 (.inl 3))) = y.1 (.inr ())
    rw [← h, Real.sqrt_sq h0]
  · refine Quot.sound ⟨-1, ?_⟩
    rw [neg_signs]
    refine cover_ext (fun _ => rfl) ?_
    show -√(y.1 (.inl 0) * (y.1 (.inl 1) + y.1 (.inl 2) + y.1 (.inl 3))) = y.1 (.inr ())
    rw [← h, Real.sqrt_sq_eq_abs, abs_of_nonpos h0, neg_neg]

/-! ## The caption -/

/-- What the proof of Theorem A gives for the star with three legs, `|graph| - |ends|`, in dimension `4`: a `4`-polytope `v`, an isomorphism `s` from `{1, -1}` to the group of its automorphisms, and a homeomorphism `Θ` from its shape space with names to the basic set `cover`, such that the
automorphism `s(-1)` acts by `(x, z) ↦ (x, -z)`. -/
structure IsProofPolytope {V : Type} (v : V → Fin 4 → ℝ) (s : ℤˣ ≃* Aut v) (Θ : ShapeSpace v ≃ₜ cover) : Prop where
  polytope : IsPolytope v
  action : ∀ w w' : Realization v, IsRenamed (s (-1) : Equiv.Perm V) w w' → Θ (cls w') = turn (Θ (cls w))

/-- The caption: `σ` is the automorphism other than the identity, `Θ₆` and `Θ₃` are the homeomorphisms from the two shape spaces to the stars. -/
structure IsFigureOne {V : Type} (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V) (Θ₆ : ShapeSpace v ≃ₜ Star 6) (Θ₃ : ShapeSpace₀ v ≃ₜ Star 3) : Prop where
  /-- The polytope has one automorphism other than the identity. -/
  ne_one : σ ≠ 1
  automorphisms : ∀ τ : Equiv.Perm V, IsCombIso v v τ ↔ τ = 1 ∨ τ = σ
  /-- It exchanges opposite legs. -/
  exchanges : ∀ w w' : Realization v, IsRenamed σ w w' → Θ₆ (cls w') = opposite (Θ₆ (cls w))
  /-- It fixes only the centre. -/
  fixes : ∀ w w' : Realization v, IsRenamed σ w w' → (cls w' = cls w ↔ Θ₆ (cls w) = centre)
  /-- To forget the names is to identify opposite legs. -/
  forget : ∀ w : Realization v, Θ₃ (cls₀ w) = fold (Θ₆ (cls w))

theorem leg_opposite (k : Fin 6) (t : Ico (0 : ℝ) 1) : leg (k + 3) t = turn (leg k t) := by
  have h : ∀ k, c6 (k + 3) = c6 k ∧ e6 (k + 3) = -e6 k := by decide
  refine cover_ext (fun i => ?_) ?_
  · show edge (c6 (k + 3)) t i = edge (c6 k) t i
    rw [(h k).1]
  · show (e6 (k + 3) : ℝ) * √((1 - t) * t) = -((e6 k : ℝ) * √((1 - t) * t))
    rw [(h k).2]; push_cast; ring

/-- Each polytope of the proof has the properties in the caption. -/
theorem figure_one_of_proof {V : Type} [Finite V] {v : V → Fin 4 → ℝ} {s : ℤˣ ≃* Aut v} {Θ : ShapeSpace v ≃ₜ cover} (h : IsProofPolytope v s Θ) :
    ∃ (Θ₆ : ShapeSpace v ≃ₜ Star 6) (Θ₃ : ShapeSpace₀ v ≃ₜ Star 3), IsFigureOne v (s (-1) : Equiv.Perm V) Θ₆ Θ₃ := by
  have equi : ∀ (g : ℤˣ) (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w) := fun g w w' hw => by
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [one_signs]
      have : w' = w := Subtype.ext (funext fun a => by have := hw a; rwa [map_one] at this)
      rw [this]
    · rw [neg_signs]; exact h.action w w' hw
  obtain ⟨T, hT⟩ := PT4.Cor.names_forgotten (G := ℤˣ) s Θ equi
  obtain ⟨O, hO⟩ := cover_orbits
  obtain ⟨H6, h6⟩ := cover_star
  obtain ⟨H3, h3⟩ := tripod_star
  have opp : ∀ p, H6 (opposite p) = turn (H6 p) := by
    rintro ⟨k, t⟩
    exact (h6 (k + 3) t).trans ((leg_opposite k t).trans (congrArg turn (h6 k t).symm))
  have fld : ∀ p, H3 (fold p) = proj (H6 p) := by
    rintro ⟨k, t⟩
    refine (h3 _ t).trans (Eq.trans ?_ (congrArg proj (h6 k t).symm))
    refine Subtype.ext ?_
    show edge (c3 (![0, 1, 2, 0, 1, 2] k)) t = edge (c6 k) t
    have : ∀ k, c3 (![0, 1, 2, 0, 1, 2] k) = c6 k := by decide
    rw [this]
  have act : ∀ w w' : Realization v, IsRenamed (s (-1) : Equiv.Perm V) w w' → H6.symm (Θ (cls w')) = opposite (H6.symm (Θ (cls w))) := fun w w' hw => by
    rw [Homeomorph.symm_apply_eq, opp, H6.apply_symm_apply]; exact h.action w w' hw
  have fix : ∀ p : Star 6, opposite p = p ↔ p = centre := by
    rintro ⟨k, t⟩
    constructor
    · intro e
      have e1 := congrArg (fun q => (H6 q).1 (.inr ())) e
      simp only [opp] at e1
      have e2 : -(H6 (pt k t)).1 (.inr ()) = (H6 (pt k t)).1 (.inr ()) := e1
      rw [h6] at e2
      have e3 : (e6 k : ℝ) * √((1 - t) * t) = 0 := by
        have : (leg k t).1 (.inr ()) = (e6 k : ℝ) * √((1 - t) * t) := rfl
        rw [this] at e2; linarith
      refine pt_centre k 0 ?_
      by_contra h0
      have : ∀ k, e6 k ≠ 0 := by decide
      exact mul_ne_zero (by exact_mod_cast this k) (root_ne h0) e3
    · intro e
      rw [e]; exact pt_centre _ _ rfl
  refine ⟨Θ.trans H6.symm, (T.trans O).trans H3.symm, ?_, fun τ => ?_, act, fun w w' hw => ?_, fun w => ?_⟩
  · intro e
    have : s (-1) = s 1 := by rw [map_one]; exact Subtype.ext e
    exact absurd (s.injective this) (by decide)
  · constructor
    · intro ht
      obtain ⟨g, hg⟩ := s.surjective ⟨τ, ht⟩
      have e : τ = (s g : Equiv.Perm V) := by rw [hg]
      rcases Int.units_eq_one_or g with rfl | rfl
      · left; rw [e, map_one]; rfl
      · right; exact e
    · rintro (rfl | rfl)
      exacts [(Aut v).one_mem, (s (-1)).2]
  · rw [← (Θ.trans H6.symm).injective.eq_iff, ← fix]
    show H6.symm (Θ (cls w')) = _ ↔ _
    rw [act w w' hw]; rfl
  · show H3.symm (O (T (cls₀ w))) = fold (H6.symm (Θ (cls w)))
    rw [Homeomorph.symm_apply_eq, fld, H6.apply_symm_apply]
    exact (congrArg O (hT w)).trans (hO _)

/-- The proof of Theorem A gives such polytopes with more than `N` vertices, for each `N`. -/
theorem proof_polytope (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (s : ℤˣ ≃* Aut v) (Θ : ShapeSpace v ≃ₜ cover), N < Fintype.card V ∧ IsProofPolytope v s Θ := by
  let _ : MulAction ℤˣ Empty := { smul := fun _ j => j, one_smul := fun j => j.elim, mul_smul := fun _ _ j => j.elim }
  obtain ⟨V, fV, v, s, Θ, W, -, h1, h2, h3, -⟩ := NamelessShapes.Solution.theorem_D 4 le_rfl ℤˣ signRep signRep_injective (Fin 4 ⊕ Unit) cover cover_basic ⟨_, (leg 0 o).2⟩ signs_basic
    (fun _ g hg => (signRep_not_reflection g hg).elim) Empty (fun _ j => j.elim) (fun _ => Empty) (fun _ => 0) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
    (fun j => j.elim) (fun j => j.elim) (fun _ j => j.elim) (fun _ j => j.elim) (fun _ j => j.elim) (fun _ j => j.elim) N
  exact ⟨V, fV, v, s, Θ, h1, h2, fun w w' h => (h3.equivariant (-1) w w' h).trans (neg_signs _)⟩

/-- **The caption of Figure 1.** For each `N` the proof of Theorem A gives for the star with three legs a `4`-polytope with more than `N` vertices. Each polytope that it gives has the properties of `IsFigureOne`. The star with three legs is the shape space with names of no polytope. -/
theorem figure_one :
    (∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (s : ℤˣ ≃* Aut v) (Θ : ShapeSpace v ≃ₜ cover), N < Fintype.card V ∧ IsProofPolytope v s Θ) ∧
    (∀ (V : Type) [Finite V] (v : V → Fin 4 → ℝ) (s : ℤˣ ≃* Aut v) (Θ : ShapeSpace v ≃ₜ cover), IsProofPolytope v s Θ →
      ∃ (Θ₆ : ShapeSpace v ≃ₜ Star 6) (Θ₃ : ShapeSpace₀ v ≃ₜ Star 3), IsFigureOne v (s (-1) : Equiv.Perm V) Θ₆ Θ₃) ∧
    ∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → IsEmpty (ShapeSpace v ≃ₜ Star 3) :=
  ⟨proof_polytope, fun _ _ _ _ _ h => figure_one_of_proof h, fun d V _ v hv =>
    ⟨fun H => ((NamelessShapes.Solution.theorem_B 3 (by norm_num)).1 (by decide) d V v hv univ isOpen_univ).false ((Homeomorph.Set.univ _).trans H)⟩⟩

end NamelessShapes.Figure
