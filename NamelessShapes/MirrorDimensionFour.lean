/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.SignedPermutations
public import NamelessShapes.ReflectionFreeGroups
public import NamelessShapes.RemarkTetrahedral
public import Library.MirrorCompact.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

In dimension four a mirror and a compact component leave one shape and at most nine vertices (Theorem 8.9 and Corollary 8.10)

=== HAND PROOF
The theorem on the matrix of the facet forms at the vertices (`PT4.M4.compact_four`, with its hand proof in `Library/MirrorCompact`) is the main step. The hand proof of each theorem of this file stands in its comment.

=== FIDELITY
See the comment of each theorem. The words polytope, realization, class, shape space with names, reflection and basic set are those of `Challenge.lean`.

Fidelity. A separate AI reader compared each Lean statement, without its name, its comments and its proof, with the printed text; the words SAME and STRONGER are the result.
* `mirror_compact_four` SAME as the first two sentences of Theorem 8.9, `nine_attained` SAME as its last sentence. `compact_condition_four` SAME as Corollary 8.10. `no_reflection_four` STRONGER than its "only if" half.
-/

namespace NamelessShapes.Reflections

open Module Set
open NamelessShapes.Challenge NamelessShapes.Remarks

/-- **Words.** Let `P` be a 4-polytope, `w` a realization of `P` and `T` an affine reflection of `ℝ^4`, perhaps oblique, that takes the set of the vertices of `w` onto itself. If the connected component of the class of
`w` in the shape space with names is compact, then `P` is projectively unique, there is exactly one class with names, and `P` has at most nine vertices.

**Hand proof.** By Theorem 8.1, for `P` or for its polar polytope `Q`, the automorphism of `T` exchanges two vertices `a`, `b`, fixes all others, and each facet contains `a` or `b`; it fixes each class of the compact component `C`. In such a class there is a
realization with the mirror `x₄ = 0`, `a = (m,1)`, `b = (m,-1)` and all other vertices in the mirror. The section with the mirror is a 3-polytope `B` with the point `m` in the relative interior of a face `Z`, and `C` is the space `N` of the pairs `(B,m)` modulo projective maps.
By the theorem of Steinitz the space `A` of the pairs modulo affine maps is a contractible manifold of dimension `e - 6 + z`, where `e` is the number of the edges of `B` and `z = dim Z`. If the forms and points of `B` do not split, `A` is `N × ℝ³`, so `N` is compact and contractible; cohomology with compact support gives
`e - 6 + z = 3`, and `N` is a point. If they split, `B` is a tetrahedron, or a pyramid over a quadrilateral with `m` at a vertex. This leaves ten pairs. In each of them `Q` has at most 7 vertices and at most 9 facets, and the relations between its vertices are determined up to positive factors, so `Q` and `P` are projectively unique.
The Lean proof takes another way: `PT4.M4.compact_four` shows that the matrix of the values of the facet forms at the vertices has an escaping path, or there are at most 6 vertices or 6 facets, or the matrix is one of three explicit ones and is unique.

**Fidelity.** SAME as Theorem 8.9 without its last sentence, which is `nine_attained`. The print says "takes the set of the vertices onto itself"; so does Lean. "Projectively unique" is written in both senses of the paper: each isomorphism of the face lattice to that of a polytope is induced by a projective map, and the shape space with names has one point. -/
theorem mirror_compact_four {V : Type} [Fintype V] (v : V → Fin 4 → ℝ) (hv : IsPolytope v) (w : Realization v) (T : (Fin 4 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ)) (hT : IsAffineReflection T)
    (hs : T '' Set.range w.1 = Set.range w.1) (hK : IsCompact (connectedComponent (cls w))) :
    ProjectivelyUnique v ∧ Nat.card (ShapeSpace v) = 1 ∧ Fintype.card V ≤ 9 := by
  have ex : ∀ i, ∃ j, T (w.1 i) = w.1 j := fun a => by
    have : T (w.1 a) ∈ Set.range w.1 := by rw [← hs]; exact ⟨_, ⟨a, rfl⟩, rfl⟩
    obtain ⟨b, hb⟩ := this; exact ⟨b, hb.symm⟩
  obtain ⟨b, a, n, h1, h2⟩ := PL.N1.affRefl_of hT
  let f : Dual ℝ (PT4Fin.Eh 4) := b • LinearMap.fst ℝ ℝ (Fin 4 → ℝ) + (∑ k, a k • LinearMap.proj k) ∘ₗ LinearMap.snd ℝ ℝ (Fin 4 → ℝ)
  have fv : ∀ c x, f (c, x) = b * c + ∑ k, a k * x k := fun c x => by
    show b * c + (∑ k, a k • (LinearMap.proj k : (Fin 4 → ℝ) →ₗ[ℝ] ℝ)) x = _
    simp
  have hR : PT4.MirC.IsRefl T f := (PT4.MirC.reflection_iff _ _).2 ⟨n, by rw [fv, h1]; ring, fun x => by rw [h2, fv, mul_one]⟩
  obtain ⟨-, h4, h5, -⟩ := PT4.M4.compact_four hv w hR ex (.inl hK)
  have h4 : Subsingleton (ShapeSpace v) := h4
  exact ⟨unique_of_one_class hv h4, Nat.card_eq_one_iff_unique.2 ⟨h4, ⟨cls w⟩⟩, h5⟩

/-- **Words.** Let `S` be compact, let `P` be a 4-polytope with more than nine vertices, and let `P`, `s`, `Θ`, `W` have the properties (i) and (ii) of Theorem D for a group `G` with a homomorphism to `O(4)`. Then no element of `G` that acts as a reflection fixes a point of `S`.

**Hand proof.** Let the reflection `g` fix `y`. By (ii) it takes the vertex `a` of `W(y)` to the vertex `s(g)a` of `W(gy) = W(y)`, so it takes the set of the vertices of `W(y)` onto itself. The shape space is homeomorphic to `S`, so it is compact, and its components are closed, hence compact.
By `mirror_compact_four` the polytope has at most nine vertices, a contradiction.

**Fidelity.** STRONGER than the "only if" half of Corollary 8.10: `S` is any compact space, `G` need not be finite, and the homomorphism to `O(4)` need not be injective. No faithful action on `S` is assumed. -/
theorem no_reflection_four {G : Type} [Group G] (ρ : G →* O 4) {S : Type} [TopologicalSpace S] [CompactSpace S] [MulAction G S] {V : Type} [Fintype V] (v : V → Fin 4 → ℝ)
    (hv : IsPolytope v) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (H : IsEquivariant ρ v s Θ W) (hN : 9 < Fintype.card V)
    (g : G) (hg : IsReflection (ρ g)) (y : S) : g • y ≠ y := fun h₀ => by
  have : CompactSpace (ShapeSpace v) := Θ.symm.compactSpace
  have pi : Function.Injective (point (d := 4)) := (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.injective
  have mv : ∀ a, coordMap (ρ g) ((W y).1 a) = (W y).1 ((s g : Equiv.Perm V) a) := fun a => pi (by
    rw [coordMap_point, H.isometry g y a, h₀])
  have := (mirror_compact_four v hv (W y) (coordMap (ρ g)) (coordMap_reflection hg) (by
    ext x; constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨_, (mv a).symm⟩
    · rintro ⟨a, rfl⟩; exact ⟨_, ⟨(s g : Equiv.Perm V).symm a, rfl⟩, by rw [mv, Equiv.apply_symm_apply]⟩) isClosed_connectedComponent.isCompact).2.2
  omega

/-- **Words.** Let a finite group `G ⊂ O(4)` act by basic maps, faithfully or not, on a non-empty compact basic set `S`, and let `N ≥ 9`. There are a 4-polytope `P` with more than `N` vertices and `s`, `Θ`, `W` with the properties (i) and (ii) of Theorem D if and only if no reflection in `G` fixes a point of `S`.

**Hand proof.** If no reflection fixes a point, use Theorem D without marked faces. The converse is `no_reflection_four`.

**Fidelity.** SAME as Corollary 8.10. The subgroup of `O(4)` is written as a finite group with an injective homomorphism. -/
theorem compact_condition_four (G : Type) [Group G] [Finite G] (ρ : G →* O 4) (hρ : Function.Injective ρ)
    (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S] (hS : IsBasic S) (hn : S.Nonempty) (hb : ActsByBasicMaps G S) (hK : IsCompact S) (N : ℕ) (hN : 9 ≤ N) :
    (∀ g, IsReflection (ρ g) → ∀ y : S, g • y ≠ y) ↔
      ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v),
        N < Fintype.card V ∧ IsPolytope v ∧ IsEquivariant ρ v s Θ W := by
  constructor
  · intro h
    exact theorem_D_no_marks le_rfl ρ hρ S hS hn hb h N
  · rintro ⟨V, fV, v, s, Θ, W, h3, h4, h5⟩ g hg y
    have : CompactSpace S := isCompact_iff_compactSpace.1 hK
    exact no_reflection_four ρ v h4 s Θ W h5 (by omega) g hg y

/-! ### the product of two triangles -/

/-- the vertices (0,0), (1,0), (0,1) of a triangle -/
def tri : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![0, 1]]

/-- the nine points (t_i, t_j) of ℝ^4, where t_0, t_1, t_2 are the vertices of the triangle -/
def triTri (p : Fin 3 × Fin 3) : Fin 4 → ℝ := ![tri p.1 0, tri p.1 1, tri p.2 0, tri p.2 1]

/-- the three barycentric coordinates `b + a₀ x + a₁ y` of the triangle -/
def bary : Fin 3 → Fin 3 → ℝ := ![![1, -1, -1], ![0, 1, 0], ![0, 0, 1]]

theorem bary_tri (i j : Fin 3) : bary i 0 + bary i 1 * tri j 0 + bary i 2 * tri j 1 = if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [bary, tri]

/-- an affine function `b + a₀ x₀ + a₁ x₁` of the first factor plus one of the second factor, at a vertex of the product -/
theorem triTri_val (b : ℝ) (i j : Fin 3) (r r' : ℝ) (q : Fin 3 × Fin 3) :
    (b + r * bary i 0 + r' * bary j 0) + ∑ k, (![r * bary i 1, r * bary i 2, r' * bary j 1, r' * bary j 2] : Fin 4 → ℝ) k * triTri q k =
      b + r * (if q.1 = i then 1 else 0) + r' * (if q.2 = j then 1 else 0) := by
  rw [← bary_tri i q.1, ← bary_tri j q.2, Fin.sum_univ_four]
  simp only [triTri, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- each vertex of the product is a face -/
theorem triTri_vertex (p : Fin 3 × Fin 3) : IsFace triTri {p} := by
  refine ⟨2 + (-1) * bary p.1 0 + (-1) * bary p.2 0, ![(-1) * bary p.1 1, (-1) * bary p.1 2, (-1) * bary p.2 1, (-1) * bary p.2 2], fun q => ?_, Set.ext fun q => ?_⟩
  · rw [triTri_val]; split_ifs <;> norm_num
  · refine (Set.mem_singleton_iff.trans Prod.ext_iff).trans (Iff.trans ?_ (Eq.congr_left (triTri_val _ _ _ _ _ q)).symm)
    by_cases h1 : q.1 = p.1 <;> by_cases h2 : q.2 = p.2 <;> simp [h1, h2] <;> norm_num

/-- the vertices with `q.1 ≠ i` are a face -/
theorem triTri_side (i : Fin 3) : IsFace triTri {q | q.1 ≠ i} := by
  refine ⟨0 + 1 * bary i 0 + 0 * bary 0 0, ![1 * bary i 1, 1 * bary i 2, 0 * bary 0 1, 0 * bary 0 2], fun q => ?_, Set.ext fun q => ?_⟩
  · rw [triTri_val]; split_ifs <;> norm_num
  · rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, triTri_val]; split_ifs with h1 h2 h2 <;> simp [h1]

/-- the vertices with `q.2 ≠ j` are a face -/
theorem triTri_side' (j : Fin 3) : IsFace triTri {q | q.2 ≠ j} := by
  refine ⟨0 + 0 * bary 0 0 + 1 * bary j 0, ![0 * bary 0 1, 0 * bary 0 2, 1 * bary j 1, 1 * bary j 2], fun q => ?_, Set.ext fun q => ?_⟩
  · rw [triTri_val]; split_ifs <;> norm_num
  · rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, triTri_val]; split_ifs with h1 h2 h2 <;> simp [h2]

theorem triTri_polytope : IsPolytope triTri := by
  refine ⟨PT4Fin.affine_of_span triTri (PT4.Pu3.span_of_forms _ fun f hf => ?_), PT4Fin.convexIndependent_of_faces triTri triTri_vertex⟩
  have ev : ∀ x : Fin 4 → ℝ, f (1, x) = f (1, 0) + ∑ k, x k * f (0, Pi.single k 1) := fun x => by
    have : ((1, x) : ℝ × (Fin 4 → ℝ)) = (1, 0) + ∑ k, x k • ((0, Pi.single k 1) : ℝ × (Fin 4 → ℝ)) := by
      refine Prod.ext ?_ (funext fun l => ?_)
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [this, map_add, map_sum]; simp only [map_smul, smul_eq_mul]
  have h : ∀ p, f (1, 0) + ∑ k, triTri p k * f (0, Pi.single k 1) = 0 := fun p => (ev _).symm.trans (hf p)
  have h0 := h (0, 0); have h1 := h (1, 0); have h2 := h (2, 0); have h3 := h (0, 1); have h4 := h (0, 2)
  simp [Fin.sum_univ_four, triTri, tri] at h0 h1 h2 h3 h4
  rw [h0, zero_add] at h1 h2 h3 h4
  refine LinearMap.prod_ext (LinearMap.ext_ring ?_) (LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_)
  · simpa using h0
  · fin_cases k
    · simpa using h1
    · simpa using h2
    · simpa using h3
    · simpa using h4

/-- a facet of the product is one of the six sides -/
theorem triTri_facet (Z : Set (Fin 3 × Fin 3)) (hZ : PT4Fin.IsFacet triTri Z) : (∃ i, Z = {q | q.1 ≠ i}) ∨ ∃ j, Z = {q | q.2 ≠ j} := by
  obtain ⟨⟨b, a, h1, h2⟩, h3, h4⟩ := hZ
  let g : Fin 3 × Fin 3 → ℝ := fun q => b + ∑ k, a k * triTri q k
  have gq : ∀ i j i' j', g (i, j) + g (i', j') = g (i, j') + g (i', j) := fun i j i' j' => by
    simp only [g, Fin.sum_univ_four]; simp [triTri]; ring
  have mem : ∀ q, q ∈ Z ↔ g q = 0 := fun q => by rw [h2]; rfl
  by_cases A : ∃ i, ∀ j, g (i, j) ≠ 0
  · obtain ⟨i, hi⟩ := A
    refine .inl ⟨i, ((h4 _ (triTri_side i) fun q hq e => hi q.2 ?_).resolve_right fun e => ?_).symm⟩
    · rw [← e]; exact (mem q).1 hq
    · have : (i, (0 : Fin 3)) ∈ {q : Fin 3 × Fin 3 | q.1 ≠ i} := by rw [e]; trivial
      exact this rfl
  by_cases B : ∃ j, ∀ i, g (i, j) ≠ 0
  · obtain ⟨j, hj⟩ := B
    refine .inr ⟨j, ((h4 _ (triTri_side' j) fun q hq e => hj q.1 ?_).resolve_right fun e => ?_).symm⟩
    · rw [← e]; exact (mem q).1 hq
    · have : ((0 : Fin 3), j) ∈ {q : Fin 3 × Fin 3 | q.2 ≠ j} := by rw [e]; trivial
      exact this rfl
  push Not at A B
  refine absurd (Set.eq_univ_of_forall fun q => ?_) h3
  obtain ⟨j', hj⟩ := A q.1
  obtain ⟨i', hi⟩ := B q.2
  have e := gq q.1 q.2 i' j'
  have p1 : 0 ≤ g (q.1, q.2) := h1 _
  have p2 : 0 ≤ g (i', j') := h1 _
  exact (mem q).2 (by rw [hj, hi] at e; show g (q.1, q.2) = 0; linarith)

/-- **Words.** The product of two triangles, with the nine vertices `(t_i, t_j)`, is a projectively unique 4-polytope with one class with names, and an affine reflection takes the set of its vertices onto itself. So the bound nine in `mirror_compact_four` is attained.

**Hand proof.** Let `λ_i`, `μ_j` be the barycentric coordinates of the two triangles. The form `(1 - λ_i) + (1 - μ_j)` is `≥ 0` at all nine points and `0` only at `(t_i, t_j)`, and the points span `ℝ^4`. So they are the vertices of a 4-polytope. A form that is `≥ 0` at the points is `g(i,j) = α_i + β_j`.
If for each `i` some `g(i,j)` is `0` and for each `j` some `g(i,j)` is `0`, then `g(i,j') = g(i',j) = 0` gives `g(i,j) + g(i',j') = 0`, so `g = 0` at all points. Hence a proper face misses all points with one fixed `i` or all with one fixed `j`, so it lies in one of the six faces `λ_i = 0`, `μ_j = 0`.
So there are at most six facets. A `d`-polytope with at most `d + 2` facets is projectively unique, since its polar has at most `d + 2` vertices, and then the only linear relation between the vectors of the vertices has signs that the face lattice determines. The exchange of the first two coordinates exchanges two vertices of the first triangle.

**Fidelity.** SAME as the last sentence of Theorem 8.9. The triangle is `(0,0), (1,0), (0,1)`; all triangles are affinely equivalent. -/
theorem nine_attained : IsPolytope triTri ∧ Fintype.card (Fin 3 × Fin 3) = 9 ∧ ProjectivelyUnique triTri ∧ Nat.card (ShapeSpace triTri) = 1 ∧
    ∃ T : (Fin 4 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ), IsAffineReflection T ∧ T '' Set.range triTri = Set.range triTri := by
  have fc : Nat.card (PT4Fin.Fct triTri) ≤ 4 + 2 := by
    let F : Fin 3 ⊕ Fin 3 → Set (Fin 3 × Fin 3) := Sum.elim (fun i => {q | q.1 ≠ i}) fun j => {q | q.2 ≠ j}
    have ex : ∀ Z : PT4Fin.Fct triTri, ∃ c, Z.1 = F c := fun Z => by
      rcases triTri_facet Z.1 ((PT4Fin.isFacet_iff triTri triTri_polytope Z.1).2 Z.2) with ⟨i, h⟩ | ⟨j, h⟩
      exacts [⟨.inl i, h⟩, ⟨.inr j, h⟩]
    choose c hc using ex
    have := Nat.card_le_card_of_injective c fun Z Z' e => Subtype.ext (by rw [hc, hc, e])
    simpa using this
  have pu : ProjectivelyUnique triTri := PT4.Dim3.few_facets triTri triTri_polytope fc
  have one : Subsingleton (ShapeSpace triTri) := PT4.M4.one_class pu
  refine ⟨triTri_polytope, by simp, pu, Nat.card_eq_one_iff_unique.2 ⟨one, ⟨cls ⟨triTri, triTri_polytope, fun Z => by simp⟩⟩⟩, swapMap 0 1, swapMap_reflection (by decide), ?_⟩
  let e : Fin 3 → Fin 3 := ![0, 2, 1]
  have he : ∀ i, e (e i) = i := by decide
  have mv : ∀ p : Fin 3 × Fin 3, swapMap 0 1 (triTri p) = triTri (e p.1, p.2) := fun p => by
    obtain ⟨i, j⟩ := p
    rw [swapMap_apply]
    funext k
    fin_cases k <;> fin_cases i <;> simp [triTri, tri, e, Equiv.swap_apply_def]
  ext x; constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨_, (mv p).symm⟩
  · rintro ⟨p, rfl⟩; exact ⟨_, ⟨(e p.1, p.2), rfl⟩, by rw [mv, he]⟩

end NamelessShapes.Reflections
