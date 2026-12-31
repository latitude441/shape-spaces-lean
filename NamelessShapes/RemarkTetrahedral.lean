/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.Solution

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The group. Let q₁, …, q₄ be the vertices of a regular tetrahedron in ℝ³ and e = (0, 1) in ℝ³ × ℝ. Let G be the group of the linear isometries g of ℝ⁴ with g(e) = e and det g = 1 that map the set of the points (q_i, 0) onto itself.
An isometry that fixes e keeps ℝ³ × 0, so G is the group of the rotations of the tetrahedron, acting on ℝ³ × ℝ. The vectors u_i = ((q_i, 0) + e)/2 are an orthonormal basis of ℝ⁴, and 2e = Σ u_i. So a permutation σ of the four names gives one
isometry g with g(u_i) = u_σ(i); it fixes e and permutes the points (q_i, 0); its determinant is the sign of σ. Conversely each g in G permutes the points (q_i, 0), so it permutes the u_i. So G is the image of the alternating group of four
names, and it has 12 elements. No element of G is a reflection, because a reflection has the determinant -1.
The polytopes. Apply Theorem D to G ⊂ O(4), to the one point S = ℝ⁰ with the only action, and to no marked faces. The condition on the reflections holds, since G has none. For each N there is a 4-polytope P with more than N vertices, an
isomorphism s from G to Aut(P), one class of realizations, and a realization W such that g takes the vertex a of W to the vertex s(g)a. Take W itself as the polytope. It has the face lattice of P, so the same automorphisms, and
one class of realizations. So each isomorphism of its face lattice to that of a polytope is induced by a projective map: it is projectively unique. By Corollary 1.2 the affine maps that take the set of the vertices of W onto itself are the elements of G.
A sequence: take N = 0 first, and then N = the number of the vertices of the last polytope.

=== FIDELITY
Printed (after Corollary 1.3): "For k=1 this gives projectively unique polytopes. For example, let G be the group of the 12 rotations of a regular tetrahedron, acting on ℝ³×ℝ. There are infinitely many projectively
unique 4-polytopes whose automorphisms are exactly these 12 maps."
Lean: `tetRot` is G as a subgroup of O(4), and `tetRot_card` says that it has 12 elements. `tetrahedral_infinitely_many`: there is a sequence of 4-polytopes, no two with isomorphic face lattices, such that each of them is projectively unique, has one class with
names, and has an isomorphism s from G to its group of automorphisms such that the isometry g takes the vertex a to the vertex s(g)a; so each automorphism is given by exactly one of the 12 maps, and each of these maps gives one. The last
clause says also that the affine maps of ℝ⁴ that take the set of the vertices onto itself are exactly these 12 maps. `unique_of_card_one` is the sentence "for k = 1 this gives projectively unique polytopes".
"Automorphisms are exactly these maps" is meant for one realization, as in Theorem D(ii); for the abstract polytope the automorphisms are permutations of the names.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `tetrahedral_infinitely_many` SAME. `tetRot_card` SAME. `unique_of_card_one` SAME: one projective class with names implies projectively unique;
that such polytopes exist for k = 1 is Corollary 1.3.
-/

namespace NamelessShapes.Remarks

open NamelessShapes.Challenge NamelessShapes.Solution

/-- `v` is projectively unique: each isomorphism from its face lattice to that of a polytope is induced by a projective map. -/
def ProjectivelyUnique {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop :=
  ∀ (W : Type) [Fintype W] (w : W → Fin d → ℝ), IsPolytope w → ∀ σ : V ≃ W, IsCombIso v w σ → IsProjIso v w σ

/-! ## The group -/

/-- The vertices of a regular tetrahedron in `ℝ³`. -/
def q : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]
/-- The points `(q_i, 0)` of `ℝ³ × ℝ`. -/
noncomputable def vtx (i : Fin 4) : EuclideanSpace ℝ (Fin 4) := point ![q i 0, q i 1, q i 2, 0]
/-- The vector `(0, 1)` of `ℝ³ × ℝ`. -/
noncomputable def axis : EuclideanSpace ℝ (Fin 4) := point ![0, 0, 0, 1]

/-- The rotations of the regular tetrahedron, acting on `ℝ³ × ℝ`: the linear isometries with determinant `1` that fix `(0, 1)` and map the set of the vertices `(q_i, 0)` onto itself. -/
def tetRot : Subgroup (O 4) where
  carrier := {g | g '' Set.range vtx = Set.range vtx ∧ g axis = axis ∧ LinearMap.det (g.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1}
  one_mem' := ⟨by show id '' _ = _; rw [Set.image_id], rfl, LinearMap.det_id⟩
  mul_mem' := by
    rintro a b ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [LinearIsometryEquiv.coe_mul, Set.image_comp, b1, a1]
    · rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, b2, a2]
    · have : ((a * b).toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = (a.toLinearEquiv : _ →ₗ[ℝ] _) * (b.toLinearEquiv : _ →ₗ[ℝ] _) := rfl
      rw [this, map_mul, a3, b3, one_mul]
  inv_mem' := by
    rintro a ⟨a1, a2, a3⟩
    have l : ∀ x, a⁻¹ (a x) = x := fun x => a.symm_apply_apply x
    refine ⟨?_, ?_, ?_⟩
    · conv_lhs => rw [← a1, ← Set.image_comp]
      rw [show (⇑a⁻¹ ∘ ⇑a) = id from funext l, Set.image_id]
    · conv_lhs => rw [← a2]
      exact l _
    · have h : ((a⁻¹).toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) * (a.toLinearEquiv : _ →ₗ[ℝ] _) = 1 := LinearMap.ext l
      have := congrArg LinearMap.det h
      rwa [map_mul, a3, mul_one, map_one] at this

/-- The orthonormal basis `((q_i, 0) + (0, 1))/2`. -/
noncomputable def uv (i : Fin 4) : EuclideanSpace ℝ (Fin 4) := (2 : ℝ)⁻¹ • (vtx i + axis)

theorem uv_on : Orthonormal ℝ uv := by
  rw [orthonormal_iff_ite]
  intro i j
  simp only [uv, vtx, axis, point, PiLp.inner_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> (simp [q]; try norm_num)

noncomputable def B : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
  OrthonormalBasis.mk uv_on (uv_on.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge

theorem B_apply (i : Fin 4) : B i = uv i := by simp [B]

/-- The isometry that permutes the basis. -/
noncomputable def perm (σ : Equiv.Perm (Fin 4)) : O 4 := B.equiv B σ

theorem perm_uv (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : perm σ (uv i) = uv (σ i) := by
  rw [← B_apply, ← B_apply]; exact OrthonormalBasis.equiv_apply_basis _ _ _ _

theorem axis_sum : axis = (2 : ℝ)⁻¹ • ∑ i, uv i := by
  ext k
  simp only [uv, vtx, axis, point, Fin.sum_univ_four]
  fin_cases k <;> simp [q] <;> norm_num

theorem vtx_eq (i : Fin 4) : vtx i = (2 : ℝ) • uv i - axis := by
  rw [uv, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, add_sub_cancel_right]

theorem perm_axis (σ : Equiv.Perm (Fin 4)) : perm σ axis = axis := by
  rw [axis_sum, map_smul, map_sum]
  simp only [perm_uv]
  rw [Equiv.sum_comp σ uv]

theorem perm_vtx (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : perm σ (vtx i) = vtx (σ i) := by
  rw [vtx_eq, vtx_eq, map_sub, map_smul, perm_uv, perm_axis]

theorem perm_det (σ : Equiv.Perm (Fin 4)) : LinearMap.det ((perm σ).toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
  rw [← LinearMap.det_toMatrix B.toBasis]
  have : LinearMap.toMatrix B.toBasis B.toBasis ((perm σ).toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = (1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix id σ := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply, B_apply]
    show B.repr (perm σ (uv j)) i = _
    rw [perm_uv, ← B_apply, OrthonormalBasis.repr_self]
    simp [Matrix.one_apply]
  rw [this, Matrix.det_permute', Matrix.det_one, mul_one]

theorem ext_uv {g h : O 4} (e : ∀ i, g (uv i) = h (uv i)) : g = h := by
  have : (g.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = h.toLinearEquiv := B.toBasis.ext fun i => by
    rw [OrthonormalBasis.coe_toBasis, B_apply]; exact e i
  exact LinearIsometryEquiv.ext fun x => LinearMap.congr_fun this x

theorem vtx_inj : Function.Injective vtx := fun i j h => uv_on.linearIndependent.injective (by simp only [uv, h])

theorem perm_mem (σ : alternatingGroup (Fin 4)) : perm σ.1 ∈ tetRot := by
  refine ⟨?_, perm_axis _, ?_⟩
  · rw [← Set.range_comp, show ⇑(perm σ.1) ∘ vtx = vtx ∘ σ.1 from funext (perm_vtx _), σ.1.surjective.range_comp]
  · rw [perm_det, Equiv.Perm.mem_alternatingGroup.1 σ.2]; simp

theorem perm_bij : Function.Bijective fun σ : alternatingGroup (Fin 4) => (⟨perm σ.1, perm_mem σ⟩ : tetRot) := by
  constructor
  · intro σ τ h
    have h' : perm σ.1 = perm τ.1 := congrArg Subtype.val h
    refine Subtype.ext (Equiv.ext fun i => vtx_inj ?_)
    rw [← perm_vtx, ← perm_vtx, h']
  · rintro ⟨g, g1, g2, g3⟩
    have ex : ∀ i, ∃ j, vtx j = g (vtx i) := fun i => by
      have : g (vtx i) ∈ g '' Set.range vtx := ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [g1] at this; exact this
    choose f hf using ex
    have fi : Function.Injective f := fun i j h => vtx_inj (g.injective (by rw [← hf, ← hf, h]))
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 fi)
    have e : perm σ = g := ext_uv fun i => by
      rw [perm_uv]
      show uv (f i) = g ((2 : ℝ)⁻¹ • (vtx i + axis))
      rw [map_smul, map_add, g2, ← hf]; rfl
    refine ⟨⟨σ, Equiv.Perm.mem_alternatingGroup.2 ?_⟩, Subtype.ext e⟩
    have := perm_det σ
    rw [e, g3] at this
    have h1 : (Equiv.Perm.sign σ : ℤ) = 1 := by exact_mod_cast this.symm
    exact Units.ext h1

/-- The group has `12` elements. -/
theorem tetRot_card : Nat.card tetRot = 12 := by
  rw [← Nat.card_eq_of_bijective _ perm_bij, Nat.card_eq_fintype_card]
  have := two_mul_card_alternatingGroup (α := Fin 4)
  rw [Fintype.card_perm, Fintype.card_fin] at this
  have f : Nat.factorial 4 = 24 := rfl
  omega

instance : Finite tetRot := Finite.of_surjective _ perm_bij.2

/-- No element of the group is a reflection. -/
theorem tetRot_no_reflection {g : O 4} (hg : g ∈ tetRot) : ¬ IsReflection g := by
  rintro ⟨a, a0, rfl⟩
  have h := hg.2.2
  have d : LinearMap.det ((Submodule.span ℝ {a})ᗮ.reflection.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = -1 := by
    have := Submodule.det_reflection (Submodule.span ℝ {a})ᗮ
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton a0, pow_one] at this
    exact this
  rw [d] at h
  norm_num at h

/-! ## One class of realizations -/

theorem face_comp {V W : Type} {d : ℕ} (w : W → Fin d → ℝ) (σ : V ≃ W) (Z : Set V) : IsFace (fun i => w (σ i)) Z ↔ IsFace w (σ '' Z) := by
  constructor
  · rintro ⟨b, a, h1, h2⟩
    refine ⟨b, a, fun j => by simpa using h1 (σ.symm j), ?_⟩
    rw [h2]; ext j
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hj; exact ⟨σ.symm j, by simpa using hj, by simp⟩
  · rintro ⟨b, a, h1, h2⟩
    refine ⟨b, a, fun i => h1 (σ i), ?_⟩
    ext i
    have := Set.ext_iff.1 h2 (σ i)
    rwa [σ.injective.mem_set_image] at this

theorem polytope_comp {V W : Type} {d : ℕ} {w : W → Fin d → ℝ} (h : IsPolytope w) (σ : V ≃ W) : IsPolytope fun i => w (σ i) :=
  ⟨by rw [show (fun i => w (σ i)) = w ∘ σ from rfl, σ.surjective.range_comp]; exact h.1, h.2.comp_embedding σ.toEmbedding⟩

theorem cls_eq {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {w w' : Realization v} : cls w = cls w' ↔ IsProjIso w.1 w'.1 (Equiv.refl V) :=
  ⟨fun h => ((names_equivalence v).eqvGen_iff).1 (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

theorem unique_of_one_class {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) (h : Subsingleton (ShapeSpace v)) : ProjectivelyUnique v := by
  intro W _ w hw σ hσ
  let r0 : Realization v := ⟨v, hv, fun Z => by simp⟩
  let r1 : Realization v := ⟨fun i => w (σ i), polytope_comp hw σ, fun Z => by
    rw [hσ Z, Equiv.coe_refl, Set.image_id]; exact (face_comp w σ Z).symm⟩
  obtain ⟨g, k, hk⟩ := cls_eq.1 (Subsingleton.elim (cls r0) (cls r1))
  exact ⟨g, k, hk⟩

/-- **After Corollary 1.3.** For `k = 1`, that is, one projective class with names, the polytope is projectively unique. -/
theorem unique_of_card_one {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) (h : Nat.card (ShapeSpace v) = 1) : ProjectivelyUnique v :=
  unique_of_one_class hv (Nat.card_eq_one_iff_unique.1 h).1

/-! ## The polytopes -/

/-- The parts of the claim for one polytope `v`: it is a projectively unique `4`-polytope with one class with names; the `12` isometries of `tetRot` permute its vertices, and `s` is the isomorphism from `tetRot`
to the group of its automorphisms that this gives; and they are the only affine maps that take the set of the vertices onto itself. -/
def IsTetrahedral {V : Type} (v : V → Fin 4 → ℝ) : Prop :=
  IsPolytope v ∧ ProjectivelyUnique v ∧ Nat.card (ShapeSpace v) = 1 ∧ (∃ s : tetRot ≃* Aut v, ∀ (g : tetRot) (a : V), (g : O 4) (point (v a)) = point (v ((s g : Equiv.Perm V) a))) ∧
    ∀ T : EuclideanSpace ℝ (Fin 4) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 4), T '' Set.range (fun a => point (v a)) = Set.range (fun a => point (v a)) ↔ ∃ g : tetRot, ∀ x, T x = (g : O 4) x

/-- With more than `N` vertices. -/
theorem tetrahedral_many (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ IsTetrahedral v := by
  let S : Set (Fin 0 → ℝ) := Set.univ
  let aS : MulAction tetRot S := { smul := fun _ y => y, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  let aJ : MulAction tetRot Empty := { smul := fun _ y => y, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have hb : ActsByBasicMaps tetRot S := fun g => by
    refine ⟨continuous_subtype_val, Empty, inferInstance, fun _ => Empty.elim, continuous_const, ∅, ∅, ?_⟩
    ext x
    refine ⟨fun _ => ⟨fun f hf => absurd hf (Finset.notMem_empty f), fun f hf => absurd hf (Finset.notMem_empty f)⟩, fun _ => ⟨⟨0, trivial⟩, funext fun i => ?_⟩⟩
    rcases i with i | i | i
    exacts [i.elim0, i.elim, i.elim0]
  have hS : IsBasic S := ⟨∅, ∅, by ext x; simp [S]⟩
  obtain ⟨V, fV, v, s, Θ, W, e, h1, h2, H, -⟩ := theorem_D 4 le_rfl tetRot tetRot.subtype tetRot.subtype_injective (Fin 0) S hS ⟨0, trivial⟩ hb (fun _ g hg => absurd hg (tetRot_no_reflection g.2))
    Empty (fun _ j => j.elim) (fun _ => Empty) (fun _ => 0) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun _ j => j.elim) (fun _ j => j.elim) (fun _ j => j.elim) (fun _ j => j.elim) N
  let y0 : S := ⟨0, trivial⟩
  have y1 : ∀ y : S, y = y0 := fun y => Subtype.ext (Subsingleton.elim _ _)
  have sv : Subsingleton (ShapeSpace v) := ⟨fun c c' => Θ.injective ((y1 _).trans (y1 _).symm)⟩
  let u := (W y0).1
  have hu : IsPolytope u := (W y0).2.1
  have F : ∀ Z : Set V, IsFace v Z ↔ IsFace u Z := fun Z => by have := (W y0).2.2 Z; rwa [Equiv.coe_refl, Set.image_id] at this
  have aut : Aut v = Aut u := by
    ext σ
    exact forall_congr' fun Z => by rw [F, F]
  -- one class
  have su : Subsingleton (ShapeSpace u) := by
    have lift : ∀ r : Realization u, IsPolytope r.1 ∧ IsCombIso v r.1 (Equiv.refl V) := fun r => ⟨r.2.1, fun Z => (F Z).trans (r.2.2 Z)⟩
    refine ⟨fun c c' => ?_⟩
    obtain ⟨r, rfl⟩ := Quot.exists_rep c
    obtain ⟨r', rfl⟩ := Quot.exists_rep c'
    exact Quot.sound ((cls_eq (v := v) (w := ⟨r.1, lift r⟩) (w' := ⟨r'.1, lift r'⟩)).1 (Subsingleton.elim _ _))
  have nu : Nonempty (ShapeSpace u) := ⟨cls ⟨u, hu, fun Z => by simp⟩⟩
  refine ⟨V, fV, u, h1, hu, unique_of_one_class hu su, Nat.card_eq_one_iff_unique.2 ⟨su, nu⟩, ⟨s.trans (MulEquiv.subgroupCongr aut), fun g a => ?_⟩, fun T => ?_⟩
  · have := H.isometry g y0 a
    rw [y1 (g • y0)] at this
    exact this
  · refine (corollary_1_2 tetRot 4 tetRot.subtype S V v s Θ W H y0 T).trans ⟨fun ⟨g, _, h⟩ => ⟨g, h⟩, fun ⟨g, h⟩ => ⟨g, y1 _, h⟩⟩

/-- **After Corollary 1.3.** There are infinitely many projectively unique `4`-polytopes, no two with isomorphic face lattices, whose automorphisms are exactly the `12` rotations of a regular tetrahedron, acting on
`ℝ³ × ℝ`. -/
theorem tetrahedral_infinitely_many : Nat.card tetRot = 12 ∧ ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (v : ∀ n, V n → Fin 4 → ℝ), (∀ n, IsTetrahedral (v n)) ∧
    ∀ m n, m ≠ n → ∀ σ : V m ≃ V n, ¬ IsCombIso (v m) (v n) σ := by
  refine ⟨tetRot_card, ?_⟩
  choose V fV P h1 h2 using tetrahedral_many
  let a : ℕ → ℕ := fun n => Nat.rec 0 (fun _ N => @Fintype.card (V N) (fV N)) n
  have mono : StrictMono a := strictMono_nat_of_lt_succ fun n => h1 (a n)
  refine ⟨fun n => V (a n), fun n => fV (a n), fun n => P (a n), fun n => h2 _, fun m n mn σ _ => mn ?_⟩
  have c : a (m + 1) = a (n + 1) := @Fintype.card_congr _ _ (fV (a m)) (fV (a n)) σ
  exact Nat.succ_injective (mono.injective c)

end NamelessShapes.Remarks
