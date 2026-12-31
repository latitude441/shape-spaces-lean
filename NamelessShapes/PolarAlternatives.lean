/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.StretchingPath
public import NamelessShapes.CarrierStars
public import Library.TwoFacetsJoint.GeneralCut

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

After Theorem E: the two alternatives are polar to each other

=== HAND PROOF
Printed (after Theorem E): "The two alternatives are polar to each other: a facet of P is a vertex of the polar polytope."

Let v list the vertices of a d-polytope P, let p be an inner point, and let P* = {y : <y, x - p> ≤ 1 for all x in P} be the polar polytope.
1. `polar_exists`. For a facet A let f_A be a form that is ≥ 0 on P and 0 exactly at the vertices in A. Since p is an inner point, f_A(p) > 0. After division by this number f_A(x) = 1 - <u_A, x - p> for one vector u_A. So <u_A, v_a - p> ≤ 1 for all a, with equality exactly for a in A. The vertices in A span its hyperplane, so u_A is unique.
2. `polar_polytope`. The cone over P is given by its rays (1, v_a) and by the forms f_A. The dual cone has the rays f_A and the forms (1, v_a). The linear bijection that takes (t, y) to the form x ↦ t - <y, x - p> takes (1, u_A) to f_A. So the points u_A are the vertices of a d-polytope, this polytope is P*, and its facets are the sets F_a = {A : a in A}, one for each vertex a of P.
3. `alternatives_polar`. Let s be an automorphism of P. It permutes the facets of P, A ↦ s(A), and it takes F_a to F_{s(a)}: a facet A contains a if and only if s(A) contains s(a). So this permutation s* of the vertices of P* is an automorphism of P*.
   Alternative (i) for P and s: there is a facet A with s(A) ≠ A such that each vertex a of P is in A or in s(A). In P*: there is a vertex A with s*(A) ≠ A such that each facet F_a contains A or s*(A). This is alternative (ii) for P* and s*.
   Alternative (ii) for P and s: there is a vertex a with s(a) ≠ a such that each facet A of P contains a or s(a). In P*: each vertex A is in F_a or in F_{s(a)} = s*(F_a). The facets F_a and F_{s(a)} are different, because some facet of P contains s(a) and not a. This is alternative (i) for P* and s*.

=== FIDELITY
The polar polytope is taken with respect to any inner point p of P, as usual; the print does not name a point. Its vertices have as names the facets of P ("a facet of P is a vertex of the polar polytope"). s and s* are the same automorphism, seen on the vertices and on the facets of P. The two alternatives are those of Theorem E, word for word. The dimension d is any number.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `alternatives_polar` STRONGER: for each automorphism, not only for one that comes from a reflection.
* `polar_exists`, `polar_polytope` SAME: the polar polytope exists, and the facets of P are its vertices.
-/

open Set Module Matrix

namespace NamelessShapes.Remarks

open NamelessShapes.Challenge PT4.Dm
open PT4Fin (hom Eh)
open PT4.Mf (chM hm)
open PT4.Du (Cht)

variable {V : Type} [Finite V] {d : ℕ}

/-- The points `u A`, one for each facet `A` of `P`, are the solutions of `⟨u A, x - p⟩ ≤ 1` on `P` with equality exactly at the vertices of `A`: they are the vertices of the polar polytope of `P` with respect to the point `p`. -/
def IsPolar (v : V → Fin d → ℝ) (p : Fin d → ℝ) (u : {A : Set V // Challenge.IsFacet v A} → Fin d → ℝ) : Prop :=
  ∀ A a, ∑ k, u A k * (v a k - p k) ≤ 1 ∧ (∑ k, u A k * (v a k - p k) = 1 ↔ a ∈ A.1)

/-- Alternative (i) of Theorem E for the polytope `v` and the permutation `s` of the names. -/
def FacetCase {U : Type} (v : U → Fin d → ℝ) (s : Equiv.Perm U) : Prop := ∃ A, Challenge.IsFacet v A ∧ s '' A ≠ A ∧ ∀ a, a ∈ A ∨ a ∈ s '' A

/-- Alternative (ii) of Theorem E for the polytope `v` and the permutation `s` of the names. -/
def VertexCase {U : Type} (v : U → Fin d → ℝ) (s : Equiv.Perm U) : Prop := ∃ a, s a ≠ a ∧ ∀ Z, Challenge.IsFacet v Z → a ∈ Z ∨ s a ∈ Z

/-- `(t, y) ↦ (t + ⟨y, p⟩, -y)` -/
noncomputable def shear (p : Fin d → ℝ) : Eh d ≃ₗ[ℝ] Eh d :=
  LinearEquiv.ofInvolutive
    { toFun := fun z => (z.1 + z.2 ⬝ᵥ p, -z.2)
      map_add' := fun z z' => Prod.ext (by simp only [Prod.fst_add, Prod.snd_add, add_dotProduct]; ring) (by simp only [Prod.snd_add, neg_add])
      map_smul' := fun c z => Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul, RingHom.id_apply]; ring) (by simp only [Prod.smul_snd, smul_neg, RingHom.id_apply]) }
    fun z => Prod.ext (by show z.1 + z.2 ⬝ᵥ p + (-z.2) ⬝ᵥ p = z.1; rw [neg_dotProduct]; ring) (neg_neg _)

/-- the vector of the form `x ↦ t - ⟨y, x - p⟩` -/
theorem shear_dot (p : Fin d → ℝ) (z : Eh d) (r : ℝ) (x : Fin d → ℝ) : chM d (shear p z) ⬝ᵥ chM d (r, x) = z.1 * r - (z.2 ⬝ᵥ x - r * (z.2 ⬝ᵥ p)) := by
  have : chM d (shear p z) ⬝ᵥ chM d (r, x) = (z.1 + z.2 ⬝ᵥ p) * r + (-z.2) ⬝ᵥ x := by
    show ∑ i, (Fin.cons (z.1 + z.2 ⬝ᵥ p) (-z.2) : Fin (d + 1) → ℝ) i * (Fin.cons r x : Fin (d + 1) → ℝ) i = _
    rw [Fin.sum_univ_succ]; rfl
  rw [this, neg_dotProduct]; ring

omit [Finite V] in
theorem shear_vertex (v : V → Fin d → ℝ) (p : Fin d → ℝ) (t : ℝ) (y : Fin d → ℝ) (a : V) : chM d (shear p (t, y)) ⬝ᵥ hm v a = t - ∑ k, y k * (v a k - p k) := by
  refine (shear_dot p (t, y) 1 (v a)).trans ?_
  have : ∑ k, y k * (v a k - p k) = y ⬝ᵥ v a - y ⬝ᵥ p := by rw [← dotProduct_sub]; rfl
  rw [this]; ring

/-- The polar polytope exists, for each inner point `p`, and the points `u A` are unique. -/
theorem polar_exists {v : V → Fin d → ℝ} (hv : Challenge.IsPolytope v) {p : Fin d → ℝ} (hp : p ∈ interior (convexHull ℝ (range v))) : ∃! u, IsPolar v p u := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite {A : Set V // Challenge.IsFacet v A}
  obtain ⟨H, P, tab⟩ := PT4.Mf.pol_aff v hv
  -- each form is positive at `p`
  have pp : ∀ A, 0 < H A ⬝ᵥ chM d (1, p) := fun A => by
    obtain ⟨a, ha⟩ := P.nz A
    have cont : Continuous fun ε : ℝ => p + ε • (p - v a) := by fun_prop
    have h0 : (fun ε : ℝ => p + ε • (p - v a)) ⁻¹' interior (convexHull ℝ (range v)) ∈ nhds (0 : ℝ) := cont.continuousAt.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hp)
    obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 h0
    have h1 : p + (δ / 2) • (p - v a) ∈ convexHull ℝ (range v) := interior_subset (hδ (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith))
    have h2 := (NamelessShapes.CarrierStars.hull_iff P (fun _ => one_pos) (fun i => (one_smul ℝ (hm v i)).symm) _).1 h1 A
    have e : chM d (1, p + (δ / 2) • (p - v a)) = (1 + δ / 2) • chM d (1, p) - (δ / 2) • hm v a := by
      have : hm v a = chM d (1, v a) := rfl
      rw [this, ← map_smul, ← map_smul, ← map_sub]; congr 1
      refine Prod.ext ?_ ?_
      · show (1 : ℝ) = (1 + δ / 2) * 1 - δ / 2 * 1; ring
      · show p + (δ / 2) • (p - v a) = (1 + δ / 2) • p - (δ / 2) • v a; module
    rw [e, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h2
    have h3 : 0 < δ / 2 * (H A ⬝ᵥ hm v a) := mul_pos (by linarith) ha
    exact pos_of_mul_pos_right (by linarith : 0 < (1 + δ / 2) * (H A ⬝ᵥ chM d (1, p))) (by linarith)
  let T : Eh d ≃ₗ[ℝ] EV (d + 1) := (shear p).trans (chM d)
  let z : {A : Set V // Challenge.IsFacet v A} → Eh d := fun A => T.symm ((H A ⬝ᵥ chM d (1, p))⁻¹ • H A)
  have Tz : ∀ A, chM d (shear p (z A)) = (H A ⬝ᵥ chM d (1, p))⁻¹ • H A := fun A => T.apply_symm_apply _
  have z1 : ∀ A, (z A).1 = 1 := fun A => by
    have h := shear_dot p (z A) 1 p
    rw [Tz, smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ (pp A).ne'] at h
    linarith
  have val : ∀ A a, 1 - ∑ k, (z A).2 k * (v a k - p k) = (H A ⬝ᵥ chM d (1, p))⁻¹ * (H A ⬝ᵥ hm v a) := fun A a => by
    rw [← shear_vertex v p 1 (z A).2 a, show ((1, (z A).2) : Eh d) = z A from Prod.ext (z1 A).symm rfl, Tz, smul_dotProduct, smul_eq_mul]
  have hz : IsPolar v p fun A => (z A).2 := fun A a => by
    have h := val A a
    have h1 : 0 ≤ (H A ⬝ᵥ chM d (1, p))⁻¹ * (H A ⬝ᵥ hm v a) := mul_nonneg (inv_pos.2 (pp A)).le (P.nn A a)
    refine ⟨by linarith, ?_⟩
    rw [← tab A a, ← sub_eq_zero, ← neg_eq_zero, neg_sub, h, mul_eq_zero, or_iff_right (inv_pos.2 (pp A)).ne']
  refine ⟨_, hz, fun u hu => funext fun A => ?_⟩
  -- unique: the form of `u A` is a multiple of the form `H A`, and both have the value `1` at `p`
  obtain ⟨c, hc⟩ := P.kf A (chM d (shear p (1, u A))) fun a ha => by
    rw [shear_vertex, (hu A a).2.2 ((tab A a).1 ha), sub_self]
  have h1 : c * (H A ⬝ᵥ chM d (1, p)) = 1 := by
    have h := shear_dot p (1, u A) 1 p
    rw [hc, smul_dotProduct, smul_eq_mul] at h
    rw [h]; ring
  have h2 : T (1, u A) = T (z A) := by
    refine hc.trans ((Tz A).trans ?_).symm
    rw [eq_inv_of_mul_eq_one_left h1]
  exact congrArg Prod.snd (T.injective h2)

/-- The points `u A` are the vertices of a `d`-polytope, namely of the polar polytope `{y : ⟨y, x - p⟩ ≤ 1 for all x ∈ P}`, and its facets are the sets `{A : a ∈ A}`, one for each vertex `a` of `P`. -/
theorem polar_polytope {v : V → Fin d → ℝ} (hv : Challenge.IsPolytope v) {p : Fin d → ℝ} {u : {A : Set V // Challenge.IsFacet v A} → Fin d → ℝ} (hu : IsPolar v p u) :
    Challenge.IsPolytope u ∧ convexHull ℝ (range u) = {y | ∀ x ∈ convexHull ℝ (range v), ∑ k, y k * (x k - p k) ≤ 1} ∧
      ∀ F : Set {A : Set V // Challenge.IsFacet v A}, Challenge.IsFacet u F ↔ ∃ a, F = {A | a ∈ A.1} := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite {A : Set V // Challenge.IsFacet v A}
  obtain ⟨H, P, tab⟩ := PT4.Mf.pol_aff v hv
  let T : Eh d ≃ₗ[ℝ] EV (d + 1) := (shear p).trans (chM d)
  have key : ∀ A, ∃ c : ℝ, 0 < c ∧ T (hom u A) = c • H A := fun A => by
    obtain ⟨c, hc⟩ := P.kf A (chM d (shear p (1, u A))) fun a ha => by
      rw [shear_vertex, (hu A a).2.2 ((tab A a).1 ha), sub_self]
    obtain ⟨a, ha⟩ := P.nz A
    have h1 : 0 < c * (H A ⬝ᵥ hm v a) := by
      rw [← smul_eq_mul, ← smul_dotProduct, ← hc, shear_vertex, sub_pos]
      exact lt_of_le_of_ne (hu A a).1 fun q => ha.ne' ((tab A a).2 ((hu A a).2.1 q))
    exact ⟨c, pos_of_mul_pos_left h1 ha.le, hc⟩
  choose c c0 hc using key
  have D := PT4.Jl.Pol.sw P
  have ch : Cht H u := ⟨T, c, fun A => ⟨c0 A, hc A⟩⟩
  refine ⟨D.dc.poly ch, ?_, fun F => ?_⟩
  · refine Subset.antisymm (convexHull_min ?_ ?_) fun y hy => ?_
    · rintro _ ⟨A, rfl⟩ x hx
      refine convexHull_min (t := {x : Fin d → ℝ | ∑ k, u A k * (x k - p k) ≤ 1}) ?_ ?_ hx
      · rintro _ ⟨a, rfl⟩; exact (hu A a).1
      · intro x hx x' hx' s t s0 t0 st
        have e : ∑ k, u A k * ((s • x + t • x') k - p k) = s * ∑ k, u A k * (x k - p k) + t * ∑ k, u A k * (x' k - p k) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have : p k = (s + t) * p k := by rw [st, one_mul]
          linear_combination (-(u A k)) * this
        show ∑ k, u A k * ((s • x + t • x') k - p k) ≤ 1
        rw [e, ← st]
        exact add_le_add (mul_le_of_le_one_right s0 hx) (mul_le_of_le_one_right t0 hx')
    · intro y hy y' hy' s t s0 t0 st x hx
      have e : ∑ k, (s • y + t • y') k * (x k - p k) = s * ∑ k, y k * (x k - p k) + t * ∑ k, y' k * (x k - p k) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [e, ← st]
      exact add_le_add (mul_le_of_le_one_right s0 (hy x hx)) (mul_le_of_le_one_right t0 (hy' x hx))
    · obtain ⟨b, b0, hb⟩ := D.comp (T (1, y)) fun a => by
        rw [dotProduct_comm]
        show 0 ≤ chM d (shear p (1, y)) ⬝ᵥ hm v a
        rw [shear_vertex, sub_nonneg]; exact hy _ (subset_convexHull _ _ ⟨a, rfl⟩)
      have e : ((1, y) : Eh d) = ∑ A, (b A * (c A)⁻¹) • ((1, u A) : Eh d) := T.injective (by
        rw [hb, map_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [map_smul, show T (1, u A) = c A • H A from hc A, smul_smul, mul_assoc, inv_mul_cancel₀ (c0 A).ne', mul_one])
      have e1 : ∑ A, b A * (c A)⁻¹ = 1 := by have := congrArg Prod.fst e; simpa [Prod.fst_sum] using this.symm
      have e2 : y = ∑ A, (b A * (c A)⁻¹) • u A := by have := congrArg Prod.snd e; simpa [Prod.snd_sum] using this
      rw [e2]; exact (convex_convexHull ℝ _).sum_mem (fun A _ => mul_nonneg (b0 A) (inv_pos.2 (c0 A)).le) e1 fun A _ => subset_convexHull _ _ ⟨A, rfl⟩
  · refine (D.dc.facets ch F).trans (exists_congr fun a => ?_)
    have : {A | hm v a ⬝ᵥ H A = 0} = {A : {A : Set V // Challenge.IsFacet v A} | a ∈ A.1} := Set.ext fun A => by
      show hm v a ⬝ᵥ H A = 0 ↔ _
      rw [dotProduct_comm]; exact tab A a
    rw [this]; exact eq_comm

/-- A permutation of the names that takes facets to facets in both directions is an automorphism of the face lattice, because each face is an intersection of facets. -/
theorem aut_of_facets {U : Type} [Finite U] {x : U → Fin d → ℝ} {t : Equiv.Perm U} (h : ∀ F, Challenge.IsFacet x F → Challenge.IsFacet x (t '' F)) (h' : ∀ F, Challenge.IsFacet x F → Challenge.IsFacet x (t.symm '' F)) : t ∈ Aut x := by
  classical
  have half : ∀ t : Equiv.Perm U, (∀ F, Challenge.IsFacet x F → Challenge.IsFacet x (t '' F)) → ∀ Z, Challenge.IsFace x Z → Challenge.IsFace x (t '' Z) := fun t h Z hZ => by
    let 𝓕 := {F : Set U // Challenge.IsFacet x F ∧ Z ⊆ F}
    have := Fintype.ofFinite 𝓕
    choose b a f0 f1 using fun F : 𝓕 => (h F.1 F.2.1).1
    have e : ∀ i, (∑ F, b F) + ∑ k, (∑ F, a F k) * x i k = ∑ F, (b F + ∑ k, a F k * x i k) := fun i => by
      rw [Finset.sum_add_distrib]; congr 1
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
    refine ⟨∑ F, b F, fun k => ∑ F, a F k, fun i => by rw [e]; exact Finset.sum_nonneg fun F _ => f0 F i, ?_⟩
    ext i
    show i ∈ t '' Z ↔ (∑ F, b F) + ∑ k, (∑ F, a F k) * x i k = 0
    rw [e, Finset.sum_eq_zero_iff_of_nonneg fun F _ => f0 F i]
    constructor
    · rintro ⟨j, hj, rfl⟩ F _
      have : t j ∈ t '' F.1 := ⟨j, F.2.2 hj, rfl⟩
      rw [f1 F] at this; exact this
    · intro hi
      refine ⟨t.symm i, ?_, t.apply_symm_apply i⟩
      by_contra q
      obtain ⟨F, F1, F2⟩ := PT4.GConv.fac_sep x Z ((PT4.GConv.isFace_vf _ _).1 hZ) _ q
      have : i ∈ t '' F.1 := by rw [f1 ⟨F.1, F.2, F1⟩]; exact hi _ (Finset.mem_univ _)
      obtain ⟨j, hj, rfl⟩ := this
      exact F2 (by rw [t.symm_apply_apply]; exact hj)
  intro Z
  refine ⟨half t h Z, fun hZ => ?_⟩
  have := half t.symm h' _ hZ
  rwa [Equiv.symm_image_image] at this

/-- **After Theorem E.** Let `u` list the vertices of the polar polytope of `P`; their names are the facets of `P`. For each automorphism `s` of `P` there is exactly one automorphism `t` of the polar polytope with `t(A) = s(A)` for each facet `A` of `P`.
The alternative (i) holds for `P` and `s` if and only if the alternative (ii) holds for the polar polytope and `t`, and (ii) holds for `P` and `s` if and only if (i) holds for the polar polytope and `t`. -/
theorem alternatives_polar {v : V → Fin d → ℝ} (hv : Challenge.IsPolytope v) {p : Fin d → ℝ} {u : {A : Set V // Challenge.IsFacet v A} → Fin d → ℝ} (hu : IsPolar v p u) (s : Aut v) :
    ∃! t : Equiv.Perm {A : Set V // Challenge.IsFacet v A}, (∀ A, (t A).1 = (s : Equiv.Perm V) '' A.1) ∧ t ∈ Aut u ∧ (FacetCase v s ↔ VertexCase u t) ∧ (VertexCase v s ↔ FacetCase u t) := by
  classical
  obtain ⟨hu1, -, hu2⟩ := polar_polytope hv hu
  have fac : ∀ (s : Aut v) A, Challenge.IsFacet v A → Challenge.IsFacet v ((s : Equiv.Perm V) '' A) := fun s A hA => PT4.Syd.aut_facet s.2 hA
  have back : ∀ (s : Aut v) (A : Set V), ((s⁻¹ : Aut v) : Equiv.Perm V) '' ((s : Equiv.Perm V) '' A) = A := fun s A => by
    rw [← Set.image_comp, ← Equiv.Perm.coe_mul]; show ((s⁻¹ * s : Aut v) : Equiv.Perm V) '' A = A; rw [inv_mul_cancel]; exact Set.image_id _
  have back' : ∀ (s : Aut v) (A : Set V), (s : Equiv.Perm V) '' (((s⁻¹ : Aut v) : Equiv.Perm V) '' A) = A := fun s A => by
    rw [← Set.image_comp, ← Equiv.Perm.coe_mul]; show ((s * s⁻¹ : Aut v) : Equiv.Perm V) '' A = A; rw [mul_inv_cancel]; exact Set.image_id _
  let t : Equiv.Perm {A : Set V // Challenge.IsFacet v A} :=
    { toFun := fun A => ⟨_, fac s _ A.2⟩
      invFun := fun A => ⟨_, fac s⁻¹ _ A.2⟩
      left_inv := fun A => Subtype.ext (back s A.1)
      right_inv := fun A => Subtype.ext (back' s A.1) }
  have ht : ∀ A, (t A).1 = (s : Equiv.Perm V) '' A.1 := fun A => rfl
  have mem : ∀ a (A : {A : Set V // Challenge.IsFacet v A}), (s : Equiv.Perm V) a ∈ (t A).1 ↔ a ∈ A.1 := fun a A => (s : Equiv.Perm V).injective.mem_set_image
  -- `t` takes the facet of `a` to the facet of `s a`
  have im : ∀ a, t '' {A | a ∈ A.1} = {A | (s : Equiv.Perm V) a ∈ A.1} := fun a => by
    ext A
    constructor
    · rintro ⟨B, hB, rfl⟩; exact (mem a B).2 hB
    · intro hA
      exact ⟨t.symm A, (mem a (t.symm A)).1 (by rw [t.apply_symm_apply]; exact hA), t.apply_symm_apply A⟩
  have im' : ∀ a, t.symm '' {A | a ∈ A.1} = {A | (s : Equiv.Perm V).symm a ∈ A.1} := fun a => by
    rw [← (s : Equiv.Perm V).apply_symm_apply a, ← im, Equiv.symm_image_image, Equiv.symm_apply_apply]
  have tA : t ∈ Aut u := by
    refine aut_of_facets (fun F hF => ?_) fun F hF => ?_
    · obtain ⟨a, rfl⟩ := (hu2 F).1 hF; exact (hu2 _).2 ⟨_, im a⟩
    · obtain ⟨a, rfl⟩ := (hu2 F).1 hF; exact (hu2 _).2 ⟨_, im' a⟩
  -- two vertices with the same facets are equal
  have sep : ∀ a b : V, {A : {A : Set V // Challenge.IsFacet v A} | a ∈ A.1} = {A | b ∈ A.1} → a = b := fun a b h => by
    by_contra ne
    obtain ⟨I, hI, h1, h2⟩ := PT4.MirC.facet_sep (v := v) ⟨v, hv, fun Z => by simp⟩ ne
    exact h2 ((Set.ext_iff.1 h ⟨I, hI⟩).2 h1)
  refine ⟨t, ⟨ht, tA, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, fun t' h' => Equiv.ext fun A => Subtype.ext ((h'.1 A).trans (ht A).symm)⟩
  · rintro ⟨A, hA, ne, al⟩
    refine ⟨⟨A, hA⟩, fun q => ne (congrArg Subtype.val q), fun Z hZ => ?_⟩
    obtain ⟨a, rfl⟩ := (hu2 Z).1 hZ
    exact al a
  · rintro ⟨A, ne, al⟩
    exact ⟨A.1, A.2, fun q => ne (Subtype.ext q), fun a => al _ ((hu2 _).2 ⟨a, rfl⟩)⟩
  · rintro ⟨a, ne, al⟩
    refine ⟨{A | a ∈ A.1}, (hu2 _).2 ⟨a, rfl⟩, ?_, fun A => ?_⟩
    · rw [im]; exact fun q => ne (sep _ _ q)
    · rw [im]; exact al A.1 A.2
  · rintro ⟨F, hF, ne, al⟩
    obtain ⟨a, rfl⟩ := (hu2 F).1 hF
    rw [im] at ne al
    exact ⟨a, fun q => ne (by rw [q]), fun Z hZ => al ⟨Z, hZ⟩⟩

end NamelessShapes.Remarks
