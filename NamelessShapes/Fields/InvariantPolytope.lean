/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.Algebraic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
inv_polyK. Let b(x, y) be the sum of the products <gx, gy> over g in G. It is an invariant positive definite form with coefficients in K. Let e be the first unit vector and r = b(e, e). For a vector u that is not 0 the point p(u) = e - 2 b(e,u) b(u,u)^(-1) u is the image of e under the b-orthogonal reflection in the hyperplane orthogonal to u, so b(p(u), p(u)) = r, and its coordinates are in K if those of u are. No square root is used. Take u = e_k + j e for each unit vector e_k and j = 0, ..., N + 1, and let W be the finite set of the points +g p(u) and -g p(u).
(1) G permutes W, W = -W, and all coordinates are in K.
(2) Each point x of W is a vertex: 1 - b(x, y)/r = b(x - y, x - y)/(2r) >= 0 for y in W, with equality only for y = x.
(3) W spans the space. For k = 0, j = 0 the vector u is e and p(u) = -e, so e is in the span of W. For each k one of the numbers b(e, e_k) and b(e, e_k + e) = b(e, e_k) + r is not 0. For this u the point p(u) is e - c u with c not 0, so u and e_k are in the span of W. Since W = -W, the affine span is the linear span.
(4) W has more than N points. For the unit vector e_1 the coordinates 1 and 0 of p(e_1 + j e) = e - c_j (e_1 + j e) are -c_j and 1 - c_j j. If two of these points are equal, then c_j = c_j' and c_j j = c_j j'. If c_j is not 0, then j = j'. If c_j = c_j' = 0, then b(e, e_1) + j r = 0 = b(e, e_1) + j' r, so j = j'.

=== STATEMENTS
* inv_polyK : Let G be a finite group that acts on R^d, d >= 2, by invertible linear maps whose matrices have entries in a field K between Q and R (K is any subfield of R; no condition on the degree). For each N there is a d-polytope with more than N vertices, all vertices in K^d, that G maps to itself (g takes the vertex b to the vertex pm(g) b, and pm is a homomorphism to the permutations of the names), and that is symmetric about 0.
* span_neg' : A family v with v = -v that spans the space linearly spans it affinely.
* on_quadric : b(p(u), p(u)) = b(e, e).
-/

/-! # Fields of realization with a group: an invariant polytope with vertices in K -/

open Module Matrix PT4.Syd

namespace NamelessShapes.Fields

/-- A family v with v = -v whose linear span is the space has the space as affine span. Hand proof: the direction of the affine span contains v_a - (-v_a) = 2 v_a. -/
theorem span_neg' {V : Type} [Nonempty V] {d : ℕ} {v : V → Fin d → ℝ} (hn : ∀ a, ∃ b, v b = -v a) (he : Submodule.span ℝ (Set.range v) = ⊤) : affineSpan ℝ (Set.range v) = ⊤ := by
  obtain ⟨a0⟩ := ‹Nonempty V›
  have nn : (affineSpan ℝ (Set.range v) : Set (Fin d → ℝ)).Nonempty := ⟨v a0, subset_affineSpan ℝ _ ⟨a0, rfl⟩⟩
  rw [← AffineSubspace.direction_eq_top_iff_of_nonempty nn, eq_top_iff, ← he, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  obtain ⟨b, hb⟩ := hn a
  have h1 := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ (Set.range v) ⟨a, rfl⟩) (subset_affineSpan ℝ (Set.range v) ⟨b, rfl⟩)
  have h2 := Submodule.smul_mem _ (2 : ℝ)⁻¹ h1
  have e : (2 : ℝ)⁻¹ • (v a -ᵥ v b) = v a := by
    rw [hb, vsub_eq_sub, sub_neg_eq_add, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rwa [e] at h2

section

variable {G : Type} [Group G] [Fintype G] {d : ℕ} (A : G →* ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)))

/-- the factor 2 b(e,u) / b(u,u) of the reflection -/
noncomputable def cR (e u : Fin d → ℝ) : ℝ := 2 * bA A e u * (bA A u u)⁻¹

/-- the image of e under the reflection in the hyperplane that is b-orthogonal to u -/
noncomputable def pR (e u : Fin d → ℝ) : Fin d → ℝ := e - cR A e u • u

/-- The point p(u) = e - 2 b(e,u)/b(u,u) u is on the quadric b(x,x) = b(e,e). Hand proof: expand the form. -/
theorem on_quadric (e : Fin d → ℝ) {u : Fin d → ℝ} (hu : u ≠ 0) : bA A (pR A e u) (pR A e u) = bA A e e := by
  have h := (bA_pos A hu).ne'
  unfold pR
  rw [bA_sub, bA_comm A e, bA_comm A (_ • u), bA_sub, bA_sub, bA_smul, bA_smul, bA_comm A e (_ • u), bA_smul, bA_smul', bA_comm A u e]
  unfold cR
  field_simp
  ring

/-- AN INVARIANT POLYTOPE WITH VERTICES IN K. Let the finite group G act on R^d, d ≥ 2, by linear maps whose matrices have entries in a subfield K of R. For each N there is a d-polytope v with more than N vertices, all of them in K^d, such that A(g) takes the vertex b to the vertex pm(g) b for a homomorphism pm from G to the permutations of the names, and such that v = -v. Hand proof: the points ±g p(u) with p(u) = e - 2 b(e,u)/b(u,u) u for the invariant form b and u = e_k + j e; they are on the quadric b(x,x) = b(e,e), so each is a vertex; the details are at the top of the file. -/
theorem inv_polyK (K : IntermediateField ℚ ℝ) (Aa : ∀ g k a, A g (Pi.single k 1) a ∈ K) (hd : 2 ≤ d) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (pm : G →* Equiv.Perm V), PU6.IsPolytope v ∧ (∀ b a, v b a ∈ K) ∧ (∀ g b, A g (v b) = v (pm g b)) ∧ N < Fintype.card V ∧ ∀ a, ∃ b, v b = -v a := by
  classical
  let o : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have o1 : i1 ≠ o := fun h => by have := congrArg Fin.val h; simp [o, i1] at this
  let e : Fin d → ℝ := Pi.single o 1
  let uu : Fin d × Fin (N + 2) → Fin d → ℝ := fun p => Pi.single p.1 1 + (p.2.1 : ℝ) • e
  have en : e ≠ 0 := fun h => by have := congrFun h o; simp [e] at this
  have un : ∀ p, uu p ≠ 0 := fun p h => by
    have h1 := congrFun h p.1
    have h2 : (0 : ℝ) ≤ (p.2.1 : ℝ) * e p.1 := mul_nonneg (Nat.cast_nonneg _) (by simp only [e, Pi.single_apply]; split_ifs <;> norm_num)
    have h3 : (1 : ℝ) + (p.2.1 : ℝ) * e p.1 = 0 := by simpa [uu] using h1
    linarith
  let r : ℝ := bA A e e
  have r0 : 0 < r := bA_pos A en
  let pt : Fin d × Fin (N + 2) → Fin d → ℝ := fun p => pR A e (uu p)
  have p1 : ∀ p, bA A (pt p) (pt p) = r := fun p => on_quadric A e (un p)
  let F : G × Bool × (Fin d × Fin (N + 2)) → Fin d → ℝ := fun p => (if p.2.1 then (1 : ℝ) else -1) • A p.1 (pt p.2.2)
  let W : Set (Fin d → ℝ) := Set.range F
  have fW : Finite W := Set.finite_range F
  have : Fintype W := Fintype.ofFinite _
  have W1 : ∀ x ∈ W, bA A x x = r := by
    rintro _ ⟨⟨g, b, k⟩, rfl⟩
    show bA A ((if b then (1 : ℝ) else -1) • _) ((if b then (1 : ℝ) else -1) • _) = r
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
  have pW : ∀ k, pt k ∈ W := fun k => ⟨⟨1, true, k⟩, by show (if true then (1 : ℝ) else -1) • A 1 _ = _; rw [map_one]; simp⟩
  let act : MulAction G W :=
    { smul := fun g x => ⟨A g x.1, WG g _ x.2⟩
      one_smul := fun x => Subtype.ext (by show A 1 x.1 = x.1; rw [map_one]; rfl)
      mul_smul := fun g h x => Subtype.ext (by show A (g * h) x.1 = A g (A h x.1); rw [map_mul]; rfl) }
  have neg : ∀ a : W, ∃ b : W, b.1 = -a.1 := fun a => ⟨⟨_, Wn _ a.2⟩, rfl⟩
  have neW : Nonempty W := ⟨⟨_, pW (o, 0)⟩⟩
  have bk : ∀ p, bA A e (uu p) = bA A e (Pi.single p.1 1) + p.2.1 * r := fun p => by
    have : uu p = Pi.single p.1 1 - (-(p.2.1 : ℝ)) • e := by simp only [uu, neg_smul, sub_neg_eq_add]
    rw [this, bA_comm, bA_sub, bA_smul, bA_comm A _ e]; ring
  -- the linear span
  have sp : Submodule.span ℝ (Set.range (Subtype.val : W → Fin d → ℝ)) = ⊤ := by
    have Ws : ∀ k, pt k ∈ Submodule.span ℝ (Set.range (Subtype.val : W → Fin d → ℝ)) := fun k => Submodule.subset_span ⟨⟨_, pW k⟩, rfl⟩
    have es : e ∈ Submodule.span ℝ (Set.range (Subtype.val : W → Fin d → ℝ)) := by
      have h1 : pt (o, 0) = -e := by
        have h2 : uu (o, 0) = e := by simp [uu, e]
        show e - cR A e (uu (o, 0)) • uu (o, 0) = -e
        have h3 : cR A e e = 2 := by unfold cR; rw [mul_assoc, mul_inv_cancel₀ (bA_pos A en).ne', mul_one]
        rw [h2, h3, two_smul]; abel
      have h2 := Submodule.neg_mem _ (Ws (o, 0))
      rwa [h1, neg_neg] at h2
    rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin d)).span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [Pi.basisFun_apply]
    obtain ⟨j, hj⟩ : ∃ j : Fin (N + 2), bA A e (uu (k, j)) ≠ 0 := by
      by_cases h : bA A e (Pi.single k 1) = 0
      · refine ⟨⟨1, by omega⟩, ?_⟩
        rw [bk, h]; simpa using r0.ne'
      · refine ⟨⟨0, by omega⟩, ?_⟩
        rw [bk]; simpa using h
    have c0 : cR A e (uu (k, j)) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hj) (inv_ne_zero (bA_pos A (un _)).ne')
    have h1 : uu (k, j) ∈ Submodule.span ℝ (Set.range (Subtype.val : W → Fin d → ℝ)) := by
      have h2 := Submodule.smul_mem _ (cR A e (uu (k, j)))⁻¹ (Submodule.sub_mem _ es (Ws (k, j)))
      have h3 : (cR A e (uu (k, j)))⁻¹ • (e - pt (k, j)) = uu (k, j) := by
        show _ • (e - (e - cR A e (uu (k, j)) • uu (k, j))) = _
        rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ c0, one_smul]
      rwa [h3] at h2
    have h2 := Submodule.sub_mem _ h1 (Submodule.smul_mem _ (j.1 : ℝ) es)
    have h3 : uu (k, j) - (j.1 : ℝ) • e = Pi.single k 1 := by simp only [uu]; abel
    rwa [h3] at h2
  refine ⟨W, inferInstance, Subtype.val, MulAction.toPermHom G W, ⟨span_neg' neg sp, ci_face fun x => ?_⟩, ?_, fun g b => rfl, ?_, neg⟩
  · refine ⟨1, fun k => -(bA A x.1 (Pi.single k 1) / r), ?_, ?_⟩
    all_goals
      have q : ∀ y : W, 1 + ∑ k, -(bA A x.1 (Pi.single k 1) / r) * y.1 k = bA A (x.1 - y.1) (x.1 - y.1) / (2 * r) := fun y => by
        have h1 : ∑ k, -(bA A x.1 (Pi.single k 1) / r) * y.1 k = -(bA A x.1 y.1 / r) := by
          rw [bA_lin A x.1 y.1, Finset.sum_div, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [h1, bA_sub, bA_comm A x.1 (x.1 - y.1), bA_comm A y.1 (x.1 - y.1), bA_sub, bA_sub, W1 _ x.2, W1 _ y.2, bA_comm A y.1 x.1]
        have := r0.ne'
        field_simp; ring
    · intro y; rw [q]; exact div_nonneg (bA_nn A _) (mul_pos two_pos r0).le
    · ext y
      show y = x ↔ _ = _
      rw [q]
      constructor
      · rintro rfl; rw [sub_self]; unfold bA; simp
      · intro h; by_contra k
        have h1 := bA_pos A (x := x.1 - y.1) fun q => k (Subtype.ext (sub_eq_zero.1 q).symm)
        exact (div_pos h1 (mul_pos two_pos r0)).ne' h
  · -- the coordinates
    have Al : ∀ g (z : Fin d → ℝ), (∀ k, z k ∈ K) → ∀ a, A g z a ∈ K := fun g z hz a => by
      rw [show z = ∑ i, z i • (Pi.single i 1 : Fin d → ℝ) from by ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum, Finset.sum_apply]
      refine sum_mem fun i _ => ?_
      rw [map_smul]; exact mul_mem (hz i) (Aa g i a)
    have sg : ∀ i j : Fin d, (Pi.single i 1 : Fin d → ℝ) j ∈ K := fun i j => by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    have uK : ∀ p a, uu p a ∈ K := fun p a => add_mem (sg _ _) (mul_mem (natCast_mem K _) (sg _ _))
    have bK : ∀ x y : Fin d → ℝ, (∀ k, x k ∈ K) → (∀ k, y k ∈ K) → bA A x y ∈ K := fun x y hx hy =>
      sum_mem fun g _ => sum_mem fun i _ => mul_mem (Al g _ hx i) (Al g _ hy i)
    have cK : ∀ p, cR A e (uu p) ∈ K := fun p => mul_mem (mul_mem (ofNat_mem K 2) (bK _ _ (sg o) (uK p))) (inv_mem (bK _ _ (uK p) (uK p)))
    have pK : ∀ p a, pt p a ∈ K := fun p a => sub_mem (sg _ _) (mul_mem (cK p) (uK p a))
    rintro ⟨_, ⟨⟨g, b, k⟩, rfl⟩⟩ a
    refine mul_mem ?_ (Al g _ (pK k) a)
    show (if b then (1 : ℝ) else -1) ∈ K
    split_ifs; exacts [one_mem _, neg_mem (one_mem _)]
  · -- the number of the vertices
    have : Function.Injective fun j : Fin (N + 2) => (⟨_, pW (i1, j)⟩ : W) := fun i j h => by
      have h' : pt (i1, i) = pt (i1, j) := congrArg Subtype.val h
      have v1 : ∀ j, pt (i1, j) i1 = -cR A e (uu (i1, j)) := fun j => by
        show e i1 - cR A e (uu (i1, j)) * ((Pi.single i1 1 : Fin d → ℝ) i1 + (j.1 : ℝ) * e i1) = _
        have : e i1 = 0 := by simp only [e]; exact Pi.single_eq_of_ne o1 _
        rw [this, Pi.single_eq_same]; ring
      have v0 : ∀ j, pt (i1, j) o = 1 - cR A e (uu (i1, j)) * j.1 := fun j => by
        show e o - cR A e (uu (i1, j)) * ((Pi.single i1 1 : Fin d → ℝ) o + (j.1 : ℝ) * e o) = _
        have h1 : e o = 1 := by simp only [e]; exact Pi.single_eq_same _ _
        have h2 : (Pi.single i1 1 : Fin d → ℝ) o = 0 := Pi.single_eq_of_ne o1.symm _
        rw [h1, h2]; ring
      have h1 := congrFun h' i1
      have h0 := congrFun h' o
      rw [v1, v1, neg_inj] at h1
      rw [v0, v0, h1] at h0
      have h2 : cR A e (uu (i1, j)) * i.1 = cR A e (uu (i1, j)) * j.1 := by linarith
      by_cases c : cR A e (uu (i1, j)) = 0
      · have z : ∀ j, cR A e (uu (i1, j)) = 0 → bA A e (uu (i1, j)) = 0 := fun j h => by
          unfold cR at h
          have h3 := (mul_eq_zero.1 h).resolve_right (inv_ne_zero (bA_pos A (un _)).ne')
          exact (mul_eq_zero.1 h3).resolve_left two_ne_zero
        have a1 := z j c
        have a2 := z i (h1.trans c)
        rw [bk] at a1 a2
        have a3 : (i.1 : ℝ) * r = j.1 * r := by linarith
        exact Fin.ext (by exact_mod_cast mul_right_cancel₀ r0.ne' a3)
      · exact Fin.ext (by exact_mod_cast mul_left_cancel₀ c h2)
    refine lt_of_lt_of_le (show N < N + 2 by omega) ?_
    rw [← Fintype.card_fin (N + 2)]
    exact Fintype.card_le_of_injective _ this

end

end NamelessShapes.Fields
