/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.AlgebraicReal.Point
public import Library.FacetEveryDimension.Prism
public import Library.SymmetryExactAnyDim.Flags
public import Library.Restriction.Defs
public import Library.FacetEveryType.Alg

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
An algebraic conjugate of a finite real representation, and an invariant polytope with algebraic vertices.
(`rep_alg`) The equations of a representation are integer polynomials in the entries. The map Y -> P(Y) = sum of Y_g M_(g^(-1)) is continuous and P(M) = |G|, so det P(Y) /= 0 near M. Algebraic points that satisfy the equations are dense near M (alg_point with rational boxes). Y_h P = P M_h by a change of the summation variable. (`inv_poly`) q(x) = the sum of |A_g x|^2 is an invariant quadratic form. Take the points +- A_g p / sqrt(q(p)) for p = the unit vectors and e_0 + j e_1, j = 0..N. All are on q = 1, so each is a vertex: 1 - b(x, y) >= 0 with equality only at y = x. The conjugate need not be orthogonal: the end theorem goes back to the given isometries by the matrix P.

Notes on the statements. Every finite group; the polytope is not the orbit of one point, so there is no condition on G. No cited theorem.

=== STATEMENTS
* rep_alg, inv_poly : An algebraic conjugate of a finite real representation, and an invariant polytope with algebraic vertices.
* near_alg : Algebraic points on integer equations, in any open set about a given point
* ci_face : Points that are faces are convex independent
* in0_neg : a polytope with v = -v has 0 inside
-/

/-! # Symmetry exact any dim: algebraic

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Syd

open PT4.Pa (RA raI ra_rat)

/-! ## 1. Algebraic points near a point -/
/-- algebraic points on integer equations, in any open set about a given point -/
theorem near_alg {N : Type} [Finite N] (x : N → ℝ) (S : Finset (MvPolynomial N ℤ)) (hS : ∀ P ∈ S, PT4.Face.ev x P = 0) {U : Set (N → ℝ)} (oU : IsOpen U) (xU : x ∈ U) :
    ∃ y : N → ℝ, (∀ i, IsAlgebraic ℚ (y i)) ∧ y ∈ U ∧ ∀ P ∈ S, PT4.Face.ev y P = 0 := by
  classical
  have := Fintype.ofFinite N
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 oU x xU
  choose lo l1 l2 using fun i => exists_rat_btwn (show x i - ε / 2 < x i by linarith)
  choose hi h1 h2 using fun i => exists_rat_btwn (show x i < x i + ε / 2 by linarith)
  let Lo : N → MvPolynomial N ℤ := fun i => MvPolynomial.C ((lo i).den : ℤ) * MvPolynomial.X i - MvPolynomial.C (lo i).num
  let Hi : N → MvPolynomial N ℤ := fun i => MvPolynomial.C (hi i).num - MvPolynomial.C ((hi i).den : ℤ) * MvPolynomial.X i
  have dp : ∀ q : ℚ, (0 : ℝ) < (q.den : ℝ) := fun q => by exact_mod_cast q.den_pos
  have dn : ∀ q : ℚ, (q.num : ℝ) = q * q.den := fun q => by exact_mod_cast (Rat.mul_den_eq_num q).symm
  have eL : ∀ (z : N → ℝ) i, PT4.Face.ev z (Lo i) = ((lo i).den : ℝ) * (z i - lo i) := fun z i => by
    simp only [PT4.Face.ev, Lo, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Int.coe_castRingHom, Int.cast_natCast]; rw [dn]; ring
  have eH : ∀ (z : N → ℝ) i, PT4.Face.ev z (Hi i) = ((hi i).den : ℝ) * (hi i - z i) := fun z i => by
    simp only [PT4.Face.ev, Hi, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Int.coe_castRingHom, Int.cast_natCast]; rw [dn]; ring
  obtain ⟨y, ya, hy⟩ := PT4.Face.alg_point x (S ∪ (Finset.univ.image Lo ∪ Finset.univ.image Hi))
  refine ⟨y, ya, hε ?_, fun P hP => (hy P (Finset.mem_union_left _ hP)).1 (hS P hP)⟩
  rw [Metric.mem_ball]
  refine lt_of_le_of_lt ((dist_pi_le_iff (half_pos ε0).le).2 fun i => ?_) (half_lt_self ε0)
  have a1 := (hy (Lo i) (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))).2 (by rw [eL]; exact mul_pos (dp _) (by linarith [l2 i]))
  have a2 := (hy (Hi i) (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))).2 (by rw [eH]; exact mul_pos (dp _) (by linarith [h1 i]))
  rw [eL] at a1; rw [eH] at a2
  have b1 := pos_of_mul_pos_right a1 (dp _).le
  have b2 := pos_of_mul_pos_right a2 (dp _).le
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [l1 i, h2 i]

/-! ## 2. The algebraic conjugate -/
theorem rep_alg {G : Type} [Group G] [Finite G] {d : ℕ} (M : G → Matrix (Fin d) (Fin d) ℝ) (M1 : M 1 = 1) (Mm : ∀ g h, M (g * h) = M g * M h) :
    ∃ (Y : G → Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin d) (Fin d) ℝ), (∀ g i j, IsAlgebraic ℚ (Y g i j)) ∧ P.det ≠ 0 ∧ ∀ g, Y g * P = P * M g := by
  classical
  have := Fintype.ofFinite G
  let N : Type := G × Fin d × Fin d
  let mt : (N → ℝ) → G → Matrix (Fin d) (Fin d) ℝ := fun x g i j => x (g, i, j)
  let PP : (N → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun x => ∑ g : G, mt x g * M g⁻¹
  let x : N → ℝ := fun n => M n.1 n.2.1 n.2.2
  let S : Finset (MvPolynomial N ℤ) := Finset.univ.image fun p : (G × G) × Fin d × Fin d =>
    ∑ k, MvPolynomial.X (p.1.1, p.2.1, k) * MvPolynomial.X (p.1.2, k, p.2.2) - MvPolynomial.X (p.1.1 * p.1.2, p.2.1, p.2.2)
  have eS : ∀ (y : N → ℝ) (p : (G × G) × Fin d × Fin d), PT4.Face.ev y (∑ k, MvPolynomial.X (p.1.1, p.2.1, k) * MvPolynomial.X (p.1.2, k, p.2.2) - MvPolynomial.X (p.1.1 * p.1.2, p.2.1, p.2.2)) =
      (mt y p.1.1 * mt y p.1.2) p.2.1 p.2.2 - mt y (p.1.1 * p.1.2) p.2.1 p.2.2 := fun y p => by
    simp only [PT4.Face.ev, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Matrix.mul_apply]; rfl
  have Pc : Continuous PP := continuous_finsetSum _ fun g _ => (continuous_matrix fun i j => continuous_apply ((g, i, j) : N)).matrix_mul continuous_const
  have Px : PP x = (Fintype.card G : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    show ∑ g : G, M g * M g⁻¹ = _
    simp only [← Mm, mul_inv_cancel, M1, Finset.sum_const, Finset.card_univ]
    exact (Nat.cast_smul_eq_nsmul ℝ _ _).symm
  obtain ⟨y, ya, yU, yS⟩ := near_alg x S (fun P hP => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hP
      rw [eS]; show (M _ * M _) _ _ - M (_ * _) _ _ = 0; rw [Mm, sub_self]) (U := {y | (PP y).det ≠ 0}) (isOpen_ne_fun Pc.matrix_det continuous_const) (by
      show (PP x).det ≠ 0
      rw [Px, Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero))
  refine ⟨mt y, PP y, fun g i j => ya _, yU, fun h => ?_⟩
  have ym : ∀ g h, mt y g * mt y h = mt y (g * h) := fun g h => by
    ext i j
    have := yS _ (Finset.mem_image_of_mem _ (Finset.mem_univ ((g, h), i, j)))
    rw [eS] at this; exact sub_eq_zero.1 this
  show mt y h * ∑ g, mt y g * M g⁻¹ = (∑ g, mt y g * M g⁻¹) * M h
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  show _ = mt y (h * g) * M (h * g)⁻¹ * M h
  rw [← Matrix.mul_assoc, ym, Matrix.mul_assoc _ (M _) (M h), ← Mm, _root_.mul_inv_rev, inv_mul_cancel_right]

/-! ## 3. Polytopes -/
/-- points that are faces are convex independent -/
theorem ci_face {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (h : ∀ i, PU6.IsFace v {i}) : ConvexIndependent ℝ v := by
  intro s i hi
  by_contra k
  obtain ⟨b, a, h1, h2⟩ := h i
  let φ : (Fin d → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ a
  have hφ : ∀ y, φ y = ∑ k, a k * y k := fun y => rfl
  have c : Convex ℝ {y | -b < φ y} := convex_halfSpace_gt φ.isLinear _
  have s1 : v '' s ⊆ {y | -b < φ y} := by
    rintro _ ⟨j, hj, rfl⟩
    have h3 : b + ∑ k, a k * v j k ≠ 0 := fun e => k (by
      have : j ∈ ({i} : Set V) := by rw [h2]; exact e
      rwa [Set.mem_singleton_iff.1 this] at hj)
    have := lt_of_le_of_ne (h1 j) h3.symm
    show -b < φ (v j); rw [hφ]; linarith
  have h4 : -b < φ (v i) := convexHull_min s1 c hi
  have h5 : i ∈ {i | b + ∑ k, a k * v i k = 0} := by rw [← h2]; rfl
  have h6 : b + ∑ k, a k * v i k = 0 := h5
  rw [hφ] at h4; linarith

theorem lin_proj {V : Type} {d : ℕ} (e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) (w : V → Fin d → ℝ) : PU6.IsProjIso w (fun a => e (w a)) (Equiv.refl V) :=
  ⟨(LinearEquiv.refl ℝ ℝ).prodCongr e, fun _ => 1, fun a => ⟨one_pos, by rw [one_smul]; rfl⟩⟩

theorem lin_poly {V : Type} [Finite V] {d : ℕ} (e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) {w : V → Fin d → ℝ} (h : PU6.IsPolytope w) : PU6.IsPolytope fun a => e (w a) := by
  refine ⟨?_, ci_face fun i => ?_⟩
  · have := (AffineEquiv.span_eq_top_iff e.toAffineEquiv (s := Set.range w)).1 h.1
    rw [← this]; congr 1
    rw [← Set.range_comp]; rfl
  · have := (PT4.G.proj_comb (lin_proj e w) {i}).1 (PT4Fin.face_vertex _ h.2 i)
    rwa [Equiv.coe_refl, Set.image_id] at this

theorem span_neg {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (hn : ∀ a, ∃ b, v b = -v a) (he : ∀ k : Fin d, ∃ (a : V) (c : ℝ), c ≠ 0 ∧ v a = c • (Pi.single k 1 : Fin d → ℝ)) (hd : 0 < d) : affineSpan ℝ (Set.range v) = ⊤ := by
  obtain ⟨a0, -⟩ := he ⟨0, hd⟩
  have nn : (affineSpan ℝ (Set.range v) : Set (Fin d → ℝ)).Nonempty := ⟨v a0, subset_affineSpan ℝ _ ⟨a0, rfl⟩⟩
  rw [← AffineSubspace.direction_eq_top_iff_of_nonempty nn, eq_top_iff, ← (Pi.basisFun ℝ (Fin d)).span_eq, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  obtain ⟨a, c, c0, ha⟩ := he k
  obtain ⟨b, hb⟩ := hn a
  have h1 := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ (Set.range v) ⟨a, rfl⟩) (subset_affineSpan ℝ (Set.range v) ⟨b, rfl⟩)
  have h2 := Submodule.smul_mem _ (2 * c)⁻¹ h1
  have e : (2 * c)⁻¹ • (v a -ᵥ v b) = Pi.basisFun ℝ (Fin d) k := by
    rw [hb, ha, vsub_eq_sub, sub_neg_eq_add, ← two_smul ℝ, smul_smul, smul_smul, Pi.basisFun_apply, mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero c0), one_smul]
  rwa [e] at h2

/-- a polytope with v = -v has 0 inside -/
theorem in0_neg {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ} (hv : PU6.IsPolytope v) (hn : ∀ a, ∃ b, v b = -v a) : In0 v := by
  intro f h1 f0
  have ne : Nonempty V := by
    by_contra k
    rw [not_nonempty_iff] at k
    exact f0 (PT4.Dm.Prm.hom_spB hv f fun b => isEmptyElim b)
  have s : ∀ a b, v b = -v a → f (1, v a) + f (1, v b) = 2 * f (1, 0) := fun a b h => by
    rw [← map_add, ← smul_eq_mul, ← map_smul]; congr 1
    rw [h]; refine Prod.ext ?_ ?_
    · show (1 : ℝ) + 1 = 2 * 1; norm_num
    · show v a + -v a = (2 : ℝ) • (0 : Fin d → ℝ); simp
  by_contra k
  refine f0 (PT4.Dm.Prm.hom_spB hv f fun a => ?_)
  obtain ⟨b, hb⟩ := hn a
  have := s a b hb
  have h2 := h1 a; have h3 := h1 b
  show f (1, v a) = 0; linarith

section

variable {G : Type} [Group G] [Fintype G] {d : ℕ} (A : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)))

/-- the invariant form -/
def bA (x y : Fin d → ℝ) : ℝ := ∑ g : G, A g x ⬝ᵥ A g y

theorem bA_inv (h : G) (x y) : bA A (A h x) (A h y) = bA A x y := by
  unfold bA
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
  show _ = A (g * h) x ⬝ᵥ A (g * h) y
  rw [map_mul]; rfl

theorem bA_comm (x y) : bA A x y = bA A y x := Finset.sum_congr rfl fun _ _ => dotProduct_comm _ _

theorem bA_smul (c : ℝ) (x y) : bA A (c • x) y = c * bA A x y := by unfold bA; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ => by rw [map_smul, smul_dotProduct, smul_eq_mul]

theorem bA_smul' (c : ℝ) (x y) : bA A x (c • y) = c * bA A x y := by rw [bA_comm, bA_smul, bA_comm]

theorem bA_sub (x y z) : bA A (x - y) z = bA A x z - bA A y z := by unfold bA; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun g _ => by rw [map_sub, sub_dotProduct]

theorem bA_nn (x) : 0 ≤ bA A x x := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem bA_pos {x} (h : x ≠ 0) : 0 < bA A x x := by
  refine lt_of_le_of_ne (bA_nn A x) fun e => h ?_
  have := (Finset.sum_eq_zero_iff_of_nonneg fun g _ => (Finset.sum_nonneg fun i _ => mul_self_nonneg (A g x i) : 0 ≤ A g x ⬝ᵥ A g x)).1 e.symm 1 (Finset.mem_univ _)
  rw [map_one] at this; exact dotProduct_self_eq_zero.1 this

theorem bA_lin (x y) : bA A x y = ∑ k, bA A x (Pi.single k 1) * y k := by
  conv_lhs => rw [show y = ∑ k, y k • (Pi.single k 1 : Fin d → ℝ) from by ext j; simp [Finset.sum_apply, Pi.single_apply]]
  unfold bA
  simp only [map_sum, map_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- the directions -/
def rr (d N : ℕ) (hd : 2 ≤ d) : Fin d ⊕ Fin (N + 1) → Fin d → ℝ
  | .inl k => Pi.single k 1
  | .inr j => Pi.single ⟨0, by omega⟩ 1 + (j.1 : ℝ) • Pi.single ⟨1, by omega⟩ 1

theorem rr_0 {N : ℕ} (hd : 2 ≤ d) (j) : rr d N hd (.inr j) ⟨0, by omega⟩ = 1 := by simp [rr]

theorem rr_1 {N : ℕ} (hd : 2 ≤ d) (j) : rr d N hd (.inr j) ⟨1, by omega⟩ = j.1 := by simp [rr]

theorem rr_ne {N : ℕ} (hd : 2 ≤ d) (k) : rr d N hd k ≠ 0 := fun h => by
  rcases k with k | j
  · have := congrFun h k; simp [rr] at this
  · have := congrFun h ⟨0, by omega⟩; rw [rr_0] at this; exact one_ne_zero this

/-- the points on the ellipsoid -/
noncomputable def pp (N : ℕ) (hd : 2 ≤ d) (k : Fin d ⊕ Fin (N + 1)) : Fin d → ℝ := (Real.sqrt (bA A (rr d N hd k) (rr d N hd k)))⁻¹ • rr d N hd k

theorem inv_poly (Aa : ∀ g k a, IsAlgebraic ℚ (A g (Pi.single k 1) a)) (hd : 2 ≤ d) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (pm : G →* Equiv.Perm V), PU6.IsPolytope v ∧ (∀ b a, IsAlgebraic ℚ (v b a)) ∧ (∀ g b, A g (v b) = v (pm g b)) ∧ N < Fintype.card V ∧ ∀ a, ∃ b, v b = -v a := by
  classical
  let F : G × Bool × (Fin d ⊕ Fin (N + 1)) → Fin d → ℝ := fun p => (if p.2.1 then (1 : ℝ) else -1) • A p.1 (pp A N hd p.2.2)
  let W : Set (Fin d → ℝ) := Set.range F
  have fW : Finite W := Set.finite_range F
  have : Fintype W := Fintype.ofFinite _
  have cp : ∀ k, 0 < (Real.sqrt (bA A (rr d N hd k) (rr d N hd k)))⁻¹ := fun k => inv_pos.2 (Real.sqrt_pos.2 (bA_pos A (rr_ne hd k)))
  have p1 : ∀ k, bA A (pp A N hd k) (pp A N hd k) = 1 := fun k => by
    unfold pp
    rw [bA_smul, bA_smul', ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (bA_nn A _), inv_mul_cancel₀ (bA_pos A (rr_ne hd k)).ne']
  have W1 : ∀ x ∈ W, bA A x x = 1 := by
    rintro _ ⟨⟨g, b, k⟩, rfl⟩
    show bA A ((if b then (1 : ℝ) else -1) • _) ((if b then (1 : ℝ) else -1) • _) = 1
    rw [bA_smul, bA_smul', bA_inv, p1]; split_ifs <;> norm_num
  have Wn : ∀ x ∈ W, -x ∈ W := by
    rintro _ ⟨⟨g, b, k⟩, rfl⟩
    refine ⟨⟨g, !b, k⟩, ?_⟩
    show (if !b then (1 : ℝ) else -1) • _ = -((if b then (1 : ℝ) else -1) • _)
    rw [← neg_smul]; congr 1; cases b <;> norm_num
  have WG : ∀ g, ∀ x ∈ W, A g x ∈ W := by
    rintro g _ ⟨⟨h, b, k⟩, rfl⟩
    refine ⟨⟨g * h, b, k⟩, ?_⟩
    show _ • A (g * h) _ = A g (_ • A h _); rw [map_smul, map_mul]; rfl
  have pW : ∀ k, pp A N hd k ∈ W := fun k => ⟨⟨1, true, k⟩, by show (if true then (1 : ℝ) else -1) • A 1 _ = _; rw [map_one]; simp⟩
  let act : MulAction G W :=
    { smul := fun g x => ⟨A g x.1, WG g _ x.2⟩
      one_smul := fun x => Subtype.ext (by show A 1 x.1 = x.1; rw [map_one]; rfl)
      mul_smul := fun g h x => Subtype.ext (by show A (g * h) x.1 = A g (A h x.1); rw [map_mul]; rfl) }
  have neg : ∀ a : W, ∃ b : W, b.1 = -a.1 := fun a => ⟨⟨_, Wn _ a.2⟩, rfl⟩
  refine ⟨W, inferInstance, Subtype.val, MulAction.toPermHom G W, ⟨span_neg neg (fun k => ?_) (by omega), ci_face fun x => ?_⟩, ?_, fun g b => rfl, ?_, neg⟩
  · exact ⟨⟨_, pW (.inl k)⟩, _, (cp (.inl k)).ne', rfl⟩
  · refine ⟨1, fun k => -bA A x.1 (Pi.single k 1), ?_, ?_⟩
    all_goals
      have e : ∀ y : W, 1 + ∑ k, -bA A x.1 (Pi.single k 1) * y.1 k = bA A (x.1 - y.1) (x.1 - y.1) / 2 := fun y => by
        rw [bA_sub, bA_comm A x.1 (x.1 - y.1), bA_comm A y.1 (x.1 - y.1), bA_sub, bA_sub, W1 _ x.2, W1 _ y.2, bA_comm A y.1 x.1, bA_lin A x.1 y.1]
        simp only [neg_mul, Finset.sum_neg_distrib]; ring
    · intro y; rw [e]; exact div_nonneg (bA_nn A _) two_pos.le
    · ext y
      show y = x ↔ _ = _
      rw [e]
      constructor
      · rintro rfl; rw [sub_self]; unfold bA; simp
      · intro h; by_contra k
        have := bA_pos A (x := x.1 - y.1) fun q => k (Subtype.ext (sub_eq_zero.1 q).symm)
        linarith
  · -- the coordinates
    have Al : ∀ g (z : Fin d → ℝ), (∀ k, z k ∈ RA) → ∀ a, A g z a ∈ RA := fun g z hz a => by
      rw [show z = ∑ i, z i • (Pi.single i 1 : Fin d → ℝ) from by ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum, Finset.sum_apply]
      refine sum_mem fun i _ => ?_
      rw [map_smul]; exact mul_mem (hz i) (raI.2 (Aa g i a))
    have rA : ∀ k a, rr d N hd k a ∈ RA := fun k a => by
      have sg : ∀ i j : Fin d, (Pi.single i 1 : Fin d → ℝ) j ∈ RA := fun i j => by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
      rcases k with k | j
      · exact sg _ _
      · exact add_mem (sg _ _) (mul_mem (by exact_mod_cast ra_rat (j.1 : ℚ)) (sg _ _))
    have pA : ∀ k a, pp A N hd k a ∈ RA := fun k a => by
      refine mul_mem (inv_mem (raI.2 (IsAlgebraic.of_pow (n := 2) two_pos ?_))) (rA k a)
      rw [Real.sq_sqrt (bA_nn A _)]
      exact raI.1 (sum_mem fun g _ => sum_mem fun i _ => mul_mem (Al g _ (rA k) i) (Al g _ (rA k) i))
    rintro ⟨_, ⟨⟨g, b, k⟩, rfl⟩⟩ a
    refine raI.1 (mul_mem ?_ (Al g _ (pA k) a))
    show (if b then (1 : ℝ) else -1) ∈ RA
    split_ifs; exacts [one_mem _, neg_mem (one_mem _)]
  · have : Function.Injective fun j : Fin (N + 1) => (⟨_, pW (.inr j)⟩ : W) := fun i j h => by
      have h' : pp A N hd (.inr i) = pp A N hd (.inr j) := congrArg Subtype.val h
      have h0 := congrFun h' ⟨0, by omega⟩
      have h1 := congrFun h' ⟨1, by omega⟩
      simp only [pp, Pi.smul_apply, rr_0, rr_1, smul_eq_mul, mul_one] at h0 h1
      rw [h0] at h1
      exact Fin.ext (by exact_mod_cast mul_left_cancel₀ (cp (.inr j)).ne' h1)
    refine lt_of_lt_of_le (Nat.lt_succ_self N) ?_
    rw [← Fintype.card_fin N.succ]
    exact Fintype.card_le_of_injective _ this

end

end PT4.Syd
