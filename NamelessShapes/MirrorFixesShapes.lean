/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.MirrorWedge
public import NamelessShapes.MirrorDimensionFour
public import NamelessShapes.BasicMaps
public import NamelessShapes.ReflectionFreeGroups
public import NamelessShapes.ReflectionsCompact
public import Library.Restrict.Lin
public import Library.Universal.Imp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

A mirror that fixes every shape, in each dimension at least five (Theorem 8.11 and Corollary 8.12)

=== HAND PROOF
Let `d ≥ 5`. `fam_exists`: over the basic set `S` there is a family `F(y)` of `(d-2)`-polytopes with one face lattice and regular coordinates such that the projective class of `F(y)` determines `y`, and such that two linear maps that agree on the vectors of the vertices of `F(y)` up to factors, one of them injective, are proportional.
In dimension 2 it is a polygon with vertices `(t, t^2)`, where four of the numbers `t` are `0, 1, 2, 3` and the others contain `y_i/(1+y_i^2)` and `1/(1+y_i^2)`; the wedge over a facet leads from each dimension to the next one.
Theorem D in dimension `d-1`, for the trivial group and one marked face, gives a `(d-1)`-polytope `Q` without an automorphism other than `1`, with the shape space `S` and with a facet that has the shape `F(y)` in each realization over `y`. `facet_form`: the form of this facet, with the value `1` at one vertex outside it, is continuous in `y`, because near a given `y` it is a quotient of two determinants.
The wedge over this facet is the polytope, by the lemmas of `MirrorWedge.lean`: each realization of it is a wedge of the family, its automorphisms are `1` and the exchange of the two copies, and the reflection in the last coordinate exchanges them.
The wedge is a known construction, polar to the vertex splitting of P. McMullen, Constructions for projectively unique polytopes, Discrete Math. 14 (1976), 347-358.

=== FIDELITY
See the comment of each theorem. The words polytope, realization, class, shape space with names, reflection and basic set are those of `Challenge.lean`. Difference between the two proofs: the paper takes for `F(y)` a cyclic polytope with some vertices moved a little, and this file takes wedges over a polygon. No theorem is cited and there is no hypothesis beyond the statements.

Fidelity. A separate AI reader compared each Lean statement, without its name, its comments and its proof, with the printed text; the words SAME and STRONGER are the result.
* `mirror_fixes_shapes` SAME as Theorem 8.11 without its last sentence. `mirror_fixes_shapes_not_four` STRONGER than its last sentence. `mirror_trivial_action`, `mirror_unique` and `mirror_unique_four` SAME as the parts (a) and (b) and the last sentence of Corollary 8.12.
-/

open Module

namespace NamelessShapes.MirrorWedge

open PT4.G
open PT4.Np (E)
open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

/-! ## 1. A family of polygons -/

/-- the point t of the parabola -/
def pr (t : ℝ) : Fin 2 → ℝ := ![t, t ^ 2]

/-- a linear map that sends the points 0, 1, 2, 3 of the parabola to the same lines as an injective one is a multiple of it -/
theorem four_fix {M : ℕ} {φ φ' : E 2 →ₗ[ℝ] E M} (hφ : Function.Injective φ) (h : ∀ j : Fin 4, ∃ k : ℝ, φ' (1, pr (j : ℕ)) = k • φ (1, pr (j : ℕ))) : ∃ c : ℝ, φ' = c • φ := by
  choose k hk using h
  let v : ℕ → E 2 := fun j => (1, pr j)
  have rel : v 3 = v 0 - (3 : ℝ) • v 1 + (3 : ℝ) • v 2 := by
    refine Prod.ext ?_ (funext fun a => ?_)
    · show (1 : ℝ) = 1 - 3 * 1 + 3 * 1; norm_num
    · fin_cases a <;> simp [v, pr] <;> norm_num
  have h0 : φ' (v 0) = k 0 • φ (v 0) := hk 0
  have h1 : φ' (v 1) = k 1 • φ (v 1) := hk 1
  have h2 : φ' (v 2) = k 2 • φ (v 2) := hk 2
  have h3 : φ' (v 3) = k 3 • φ (v 3) := hk 3
  rw [rel] at h3
  have z : (k 0 - k 3) • v 0 - (3 * (k 1 - k 3)) • v 1 + (3 * (k 2 - k 3)) • v 2 = 0 := hφ (by
    rw [map_zero]
    simp only [map_add, map_sub, map_smul, h0, h1, h2] at h3 ⊢
    rw [← sub_eq_zero] at h3
    rw [← h3]
    module)
  have c0 : (k 0 - k 3) * 1 - 3 * (k 1 - k 3) * 1 + 3 * (k 2 - k 3) * 1 = 0 := congrArg Prod.fst z
  have c1 : (k 0 - k 3) * 0 - 3 * (k 1 - k 3) * 1 + 3 * (k 2 - k 3) * 2 = 0 := by simpa [v, pr] using congrFun (congrArg Prod.snd z) 0
  have c2 : (k 0 - k 3) * 0 - 3 * (k 1 - k 3) * 1 + 3 * (k 2 - k 3) * 2 ^ 2 = 0 := by simpa [v, pr] using congrFun (congrArg Prod.snd z) 1
  have k2 : k 2 = k 3 := by linarith
  have k1 : k 1 = k 3 := by linarith
  have k0 : k 0 = k 3 := by linarith
  refine ⟨k 3, LinearMap.ext fun x => ?_⟩
  have ex : x = (x.1 - 3 / 2 * x.2 0 + 1 / 2 * x.2 1) • v 0 + (2 * x.2 0 - x.2 1) • v 1 + (-1 / 2 * x.2 0 + 1 / 2 * x.2 1) • v 2 := by
    refine Prod.ext ?_ (funext fun a => ?_)
    · show x.1 = _ * 1 + _ * 1 + _ * 1; ring
    · fin_cases a <;> simp [v, pr] <;> ring
  rw [ex]
  simp only [map_add, map_smul, h0, h1, h2, k0, k1, k2, LinearMap.smul_apply]

section
variable {s : Type} [Fintype s]

/-- the small numbers: 0 four times, then y/(1+y²) and 1/(1+y²) for each coordinate -/
noncomputable def gg (y : s → ℝ) (j : ℕ) : ℝ :=
  if h : 4 ≤ j ∧ j - 4 < Fintype.card s then y ((Fintype.equivFin s).symm ⟨j - 4, h.2⟩) / (1 + y ((Fintype.equivFin s).symm ⟨j - 4, h.2⟩) ^ 2)
  else if h : 4 + Fintype.card s ≤ j ∧ j - 4 - Fintype.card s < Fintype.card s then 1 / (1 + y ((Fintype.equivFin s).symm ⟨j - 4 - Fintype.card s, h.2⟩) ^ 2) else 0

theorem gg_le (y : s → ℝ) (j : ℕ) : |gg y j| ≤ 1 := by
  unfold gg
  split_ifs with h h
  · obtain ⟨t, ht⟩ : ∃ t, t = y ((Fintype.equivFin s).symm ⟨j - 4, h.2⟩) := ⟨_, rfl⟩
    rw [← ht, abs_div, abs_of_pos (show 0 < 1 + t ^ 2 by positivity), div_le_one (by positivity), abs_le]
    constructor <;> nlinarith [sq_nonneg (t - 1), sq_nonneg (t + 1)]
  · obtain ⟨t, ht⟩ : ∃ t, t = y ((Fintype.equivFin s).symm ⟨j - 4 - Fintype.card s, h.2⟩) := ⟨_, rfl⟩
    rw [← ht, abs_of_pos (by positivity), div_le_one (by positivity)]
    nlinarith [sq_nonneg t]
  · simp

/-- the parameters -/
noncomputable def tt (y : s → ℝ) (j : ℕ) : ℝ := j + gg y j / 4

theorem tt_lt (y : s → ℝ) {i j : ℕ} (h : i < j) : tt y i < tt y j := by
  have h1 := abs_le.1 (gg_le y i); have h2 := abs_le.1 (gg_le y j)
  have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  unfold tt; linarith [h1.2, h2.1]

theorem tt_four (y : s → ℝ) {j : ℕ} (h : j < 4) : tt y j = j := by
  have : gg y j = 0 := by
    unfold gg
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  rw [tt, this]; simp

theorem tt_inj {y y' : s → ℝ} (h : ∀ j, j < 2 * Fintype.card s + 4 → tt y j = tt y' j) : y = y' := by
  have g : ∀ j, j < 2 * Fintype.card s + 4 → gg y j = gg y' j := fun j hj => by have := h j hj; unfold tt at this; linarith
  funext i
  obtain ⟨a, ha⟩ : ∃ a, a = Fintype.equivFin s i := ⟨_, rfl⟩
  have hi : i = (Fintype.equivFin s).symm a := by rw [ha, Equiv.symm_apply_apply]
  have al := a.2
  have g1 := g (4 + a) (by omega)
  have g2 := g (4 + Fintype.card s + a) (by omega)
  unfold gg at g1 g2
  rw [dite_eq_left (by omega), dite_eq_left (by omega)] at g1
  rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_left (by omega)] at g2
  have e1 : (⟨4 + a - 4, by omega⟩ : Fin (Fintype.card s)) = a := Fin.ext (by simp)
  have e2 : (⟨4 + Fintype.card s + a - 4 - Fintype.card s, by omega⟩ : Fin (Fintype.card s)) = a := Fin.ext (by show 4 + Fintype.card s + a.1 - 4 - Fintype.card s = a.1; omega)
  simp only [e1] at g1
  simp only [e2] at g2
  rw [← hi] at g1 g2
  have p1 : 0 < 1 + y i ^ 2 := by positivity
  have p2 : 0 < 1 + y' i ^ 2 := by positivity
  rw [div_eq_div_iff p1.ne' p2.ne'] at g2
  have g3 : 1 + y i ^ 2 = 1 + y' i ^ 2 := by linarith
  rw [g3] at g1
  exact (div_left_inj' p2.ne').1 g1

/-- the polygon -/
noncomputable def Gp (y : s → ℝ) (j : Fin (2 * Fintype.card s + 4)) : Fin 2 → ℝ := pr (tt y j)

/-- the forms on the plane -/
def qf (A B C : ℝ) : E 2 →ₗ[ℝ] ℝ := A • LinearMap.fst ℝ ℝ (Fin 2 → ℝ) + (B • LinearMap.proj 0 + C • LinearMap.proj 1) ∘ₗ LinearMap.snd ℝ ℝ (Fin 2 → ℝ)

theorem qf_pr (A B C t : ℝ) : qf A B C (1, pr t) = A + B * t + C * t ^ 2 := by
  show A * 1 + (B * t + C * t ^ 2) = _; ring

theorem qf_all (g : E 2 →ₗ[ℝ] ℝ) : ∃ A B C, g = qf A B C := by
  refine ⟨g (1, 0), g (0, Pi.single 0 1), g (0, Pi.single 1 1), LinearMap.ext fun x => ?_⟩
  have ex : x = x.1 • ((1, 0) : E 2) + x.2 0 • ((0, Pi.single 0 1) : E 2) + x.2 1 • ((0, Pi.single 1 1) : E 2) := by
    refine Prod.ext ?_ (funext fun a => ?_)
    · show x.1 = x.1 * 1 + x.2 0 * 0 + x.2 1 * 0; ring
    · fin_cases a <;> simp
  conv_lhs => rw [ex]
  simp only [map_add, map_smul, smul_eq_mul]
  show _ = g (1, 0) * x.1 + (g (0, Pi.single 0 1) * x.2 0 + g (0, Pi.single 1 1) * x.2 1)
  ring

/-- the polygons have one face lattice: a form with two zeros t_i, t_j is C (t - t_i)(t - t_j), and its signs depend on the order only -/
theorem gp_comb (y y' : s → ℝ) : IsCombIso (Gp y) (Gp y') (Equiv.refl _) := by
  have key : ∀ (y y' : s → ℝ) (f : E 2 →ₗ[ℝ] ℝ), (∀ v, 0 ≤ f (1, Gp y v)) → ∃ f' : E 2 →ₗ[ℝ] ℝ, (∀ v, 0 ≤ f' (1, Gp y' v)) ∧ ∀ v, f' (1, Gp y' v) = 0 ↔ f (1, Gp y v) = 0 := fun y y' f hf => by
    obtain ⟨A, B, C, rfl⟩ := qf_all f
    have fv : ∀ v, qf A B C (1, Gp y v) = A + B * tt y v + C * tt y v ^ 2 := fun v => qf_pr A B C _
    have ne : ∀ (z : s → ℝ) {i j : Fin (2 * Fintype.card s + 4)}, i ≠ j → tt z i ≠ tt z j := fun z i j h => by
      rcases lt_or_gt_of_ne (fun q : (i : ℕ) = j => h (Fin.ext q)) with q | q
      · exact (tt_lt z q).ne
      · exact (tt_lt z q).ne'
    by_cases h2 : ∃ i j : Fin (2 * Fintype.card s + 4), i < j ∧ qf A B C (1, Gp y i) = 0 ∧ qf A B C (1, Gp y j) = 0
    · obtain ⟨i, j, ij, hi, hj⟩ := h2
      have n1 := ne y ij.ne
      rw [fv] at hi hj
      have hB : B = -C * (tt y i + tt y j) := by
        have : (tt y i - tt y j) * (B + C * (tt y i + tt y j)) = 0 := by linear_combination hi - hj
        have := (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 n1); linarith
      have hA : A = C * (tt y i * tt y j) := by rw [hB] at hi; linear_combination hi
      have fac : ∀ v, qf A B C (1, Gp y v) = C * ((tt y v - tt y i) * (tt y v - tt y j)) := fun v => by rw [fv, hB, hA]; ring
      have fac' : ∀ v, qf (C * (tt y' i * tt y' j)) (-C * (tt y' i + tt y' j)) C (1, Gp y' v) = C * ((tt y' v - tt y' i) * (tt y' v - tt y' j)) := fun v => by
        rw [Gp, qf_pr]; ring
      refine ⟨qf (C * (tt y' i * tt y' j)) (-C * (tt y' i + tt y' j)) C, fun v => ?_, fun v => ?_⟩
      · have h1 := hf v
        rw [fac] at h1; rw [fac']
        rcases eq_or_ne v i with rfl | vi
        · simp
        rcases eq_or_ne v j with rfl | vj
        · simp
        have ij' : (i : ℕ) < j := ij
        rcases lt_or_gt_of_ne (fun q : (v : ℕ) = i => vi (Fin.ext q)) with q | q
        · have a1 := tt_lt y q; have a2 := tt_lt y (q.trans ij'); have b1 := tt_lt y' q; have b2 := tt_lt y' (q.trans ij')
          have c1 : 0 ≤ C := nonneg_of_mul_nonneg_left h1 (mul_pos_of_neg_of_neg (by linarith) (by linarith))
          exact mul_nonneg c1 (mul_pos_of_neg_of_neg (by linarith) (by linarith)).le
        · rcases lt_or_gt_of_ne (fun q : (v : ℕ) = j => vj (Fin.ext q)) with r | r
          · have a1 := tt_lt y q; have a2 := tt_lt y r; have b1 := tt_lt y' q; have b2 := tt_lt y' r
            have a3 : (tt y v - tt y i) * (tt y v - tt y j) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
            have b3 : (tt y' v - tt y' i) * (tt y' v - tt y' j) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
            have c1 : C ≤ 0 := by by_contra c; push Not at c; linarith [mul_neg_of_pos_of_neg c a3]
            exact mul_nonneg_of_nonpos_of_nonpos c1 b3.le
          · have a1 := tt_lt y q; have a2 := tt_lt y r; have b1 := tt_lt y' q; have b2 := tt_lt y' r
            have c1 : 0 ≤ C := nonneg_of_mul_nonneg_left h1 (mul_pos (by linarith) (by linarith))
            exact mul_nonneg c1 (mul_pos (by linarith) (by linarith)).le
      · have e : ∀ z : s → ℝ, C * ((tt z v - tt z i) * (tt z v - tt z j)) = 0 ↔ C = 0 ∨ v = i ∨ v = j := fun z => by
          have k : ∀ u, tt z v - tt z u.1 = 0 ↔ v = u := fun u => ⟨fun h => by by_contra q; exact ne z q (sub_eq_zero.1 h), fun h => by rw [h, sub_self]⟩
          rw [mul_eq_zero, mul_eq_zero, k, k]
        rw [fac, fac', e, e]
    · by_cases h1 : ∃ i, qf A B C (1, Gp y i) = 0
      · obtain ⟨i, hi⟩ := h1
        have g : ∀ v, qf (tt y' i ^ 2) (-2 * tt y' i) 1 (1, Gp y' v) = (tt y' v - tt y' i) ^ 2 := fun v => by rw [Gp, qf_pr]; ring
        refine ⟨qf (tt y' i ^ 2) (-2 * tt y' i) 1, fun v => by rw [g]; positivity, fun v => ?_⟩
        rw [g]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have : v = i := by by_contra q; exact ne y' q (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h))
          rw [this]; exact hi
        · have : v = i := by
            by_contra q
            rcases lt_or_gt_of_ne q with r | r
            · exact h2 ⟨v, i, r, h, hi⟩
            · exact h2 ⟨i, v, r, hi, h⟩
          rw [this]; simp
      · refine ⟨qf 1 0 0, fun v => ?_, fun v => ?_⟩
        · rw [Gp, qf_pr]; norm_num
        · rw [Gp, qf_pr]
          exact iff_of_false (by norm_num) fun h => h1 ⟨v, h⟩
  exact forms_comb (key y y') (key y' y)

theorem gp_poly (y : s → ℝ) : IsPolytope (Gp y) := by
  refine ⟨PT4Fin.affine_of_span _ ?_, PT4Fin.convexIndependent_of_faces _ fun i => ?_⟩
  · by_contra h
    obtain ⟨F, F0, hF⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    obtain ⟨A, B, C, rfl⟩ := qf_all F
    have hv : ∀ j : ℕ, j < 4 → A + B * j + C * (j : ℝ) ^ 2 = 0 := fun j hj => by
      have h1 : qf A B C (1, Gp y ⟨j, by omega⟩) = 0 := hF (Submodule.subset_span ⟨⟨j, by omega⟩, rfl⟩)
      rw [Gp, qf_pr] at h1
      have h2 := tt_four y hj
      simp only at h1
      rwa [h2] at h1
    have h0 := hv 0 (by norm_num); have h1 := hv 1 (by norm_num); have h2 := hv 2 (by norm_num)
    norm_num at h0 h1 h2
    have hC : C = 0 := by linarith
    have hB : B = 0 := by linarith
    apply F0; rw [h0, hB, hC]
    ext <;> simp [qf]
  · refine (face_iff _ _).2 ⟨qf (tt y i ^ 2) (-2 * tt y i) 1, fun v => ?_, ?_⟩
    · rw [Gp, qf_pr]; nlinarith [sq_nonneg (tt y v - tt y i)]
    · ext v
      show v = i ↔ _ = 0
      rw [Gp, qf_pr, show tt y i ^ 2 + -2 * tt y i * tt y v + 1 * tt y v ^ 2 = (tt y v - tt y i) ^ 2 by ring]
      refine ⟨fun h => by rw [h]; simp, fun h => ?_⟩
      by_contra q
      have := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
      rcases lt_or_gt_of_ne (fun q' : (v : ℕ) = i => q (Fin.ext q')) with r | r
      · exact (tt_lt y r).ne this
      · exact (tt_lt y r).ne' this

theorem gp_four (y : s → ℝ) (j : Fin 4) : Gp y ⟨j, by have := j.2; omega⟩ = pr (j : ℕ) := by
  show pr (tt y j) = _; rw [tt_four y j.2]

theorem gp_irr (y : s → ℝ) : Irr (Gp y) := fun M φ φ' hφ h => four_fix hφ fun j => by
  obtain ⟨k, hk⟩ := h ⟨j, by have := j.2; omega⟩
  rw [gp_four] at hk; exact ⟨k, hk⟩

theorem gp_det {y y' : s → ℝ} (h : IsProjIso (Gp y) (Gp y') (Equiv.refl _)) : y = y' := by
  obtain ⟨g, k, hk⟩ := h
  obtain ⟨c, hc⟩ := four_fix (φ := LinearMap.id) (φ' := g.toLinearMap) Function.injective_id fun j => by
    have := (hk ⟨j, by have := j.2; omega⟩).2
    rw [Equiv.refl_apply, gp_four, gp_four] at this
    exact ⟨_, this⟩
  refine tt_inj fun j hj => ?_
  have h1 := (hk ⟨j, hj⟩).2
  have h2 : g (1, Gp y ⟨j, hj⟩) = c • (1, Gp y ⟨j, hj⟩) := LinearMap.congr_fun hc _
  rw [Equiv.refl_apply, h2] at h1
  have e1 : c * 1 = k ⟨j, hj⟩ * 1 := congrArg Prod.fst h1
  have e2 : c * tt y j = k ⟨j, hj⟩ * tt y' j := congrFun (congrArg Prod.snd h1) 0
  rw [mul_one, mul_one] at e1
  rw [e1] at e2
  exact mul_left_cancel₀ (hk ⟨j, hj⟩).1.ne' e2

/-- the form of the edge t = 0, 1 -/
def me : E 2 →ₗ[ℝ] ℝ := qf 0 (-1) 1

/-- the names 0, 1 -/
def R01 (n : ℕ) : Set (Fin n) := {j | (j : ℕ) < 2}

theorem me_val (y : s → ℝ) (j : Fin (2 * Fintype.card s + 4)) : me (1, Gp y j) = tt y j * (tt y j - 1) := by
  rw [Gp, me, qf_pr]; ring

theorem gp_bs (y : s → ℝ) : Bs (Gp y) me (R01 _) := by
  have big : ∀ j : Fin (2 * Fintype.card s + 4), j ∉ R01 _ → 0 < me (1, Gp y j) := fun j hj => by
    have h1 : 1 < (j : ℕ) := by unfold R01 at hj; simp only [Set.mem_ofPred_eq] at hj; omega
    have := tt_lt y h1
    rw [tt_four y (by norm_num)] at this
    push_cast at this
    rw [me_val]; exact mul_pos (by linarith) (by linarith)
  have sm : ∀ j : Fin (2 * Fintype.card s + 4), j ∈ R01 _ → me (1, Gp y j) = 0 := fun j hj => by
    have h1 : (j : ℕ) < 2 := hj
    rw [me_val, tt_four y (by omega)]
    rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1) with h | h <;> rw [h] <;> simp
  refine ⟨gp_poly y, fun j => ?_, fun j => ⟨fun h => ?_, sm j⟩, fun g hg => ?_, ⟨⟨2, by omega⟩, ⟨3, by omega⟩, by simp [R01], by simp [R01], by simp⟩⟩
  · by_cases h : j ∈ R01 _
    · exact (sm j h).ge
    · exact (big j h).le
  · by_contra hj; exact (big j hj).ne' h
  · have h0 := hg ⟨0, by omega⟩ (by simp [R01])
    have h1 := hg ⟨1, by omega⟩ (by simp [R01])
    obtain ⟨A, B, C, rfl⟩ := qf_all g
    rw [Gp, qf_pr] at h0 h1
    simp only [tt_four y (show 0 < 4 by norm_num), tt_four y (show 1 < 4 by norm_num)] at h0 h1
    norm_num at h0 h1
    refine ⟨C, LinearMap.ext fun x => ?_⟩
    have hB : B = -C := by linarith
    rw [h0, hB]
    show 0 * x.1 + (-C * x.2 0 + C * x.2 1) = C * (0 * x.1 + (-1 * x.2 0 + 1 * x.2 1))
    ring
end

/-! ## 2. A family in each dimension -/

/-- a family of `D`-polytopes with a facet `R`: one face lattice, the projective class with names determines `y`, no freedom in the factors of the vertices, regular coordinates -/
structure Fam {Y ν I : Type} {D : ℕ} (co : Y → ν → ℝ) (F : Y → I → Fin D → ℝ) (m : Y → E D →ₗ[ℝ] ℝ) (R : Set I) : Prop where
  bs : ∀ y, Bs (F y) (m y) R
  comb : ∀ y y', IsCombIso (F y) (F y') (Equiv.refl I)
  det : ∀ y y', IsProjIso (F y) (F y') (Equiv.refl I) → y = y'
  irr : ∀ y, Irr (F y)
  reg : ∀ i k, Reg co fun y => F y i k
  regm : ∀ i, Reg co fun y => m y (1, F y i)

theorem Fam.step {Y ν I : Type} [Finite I] {D : ℕ} {co : Y → ν → ℝ} {F : Y → I → Fin D → ℝ} {m : Y → E D →ₗ[ℝ] ℝ} {R : Set I} (H : Fam co F m R) :
    Fam co (fun y => we (F y) (m y) R) (fun y => fm (-1) (m y) (-1)) (Set.range (Sum.inl : I → Wn R)) := by
  have vl : ∀ y a, fm (-1) (m y) (-1) (1, we (F y) (m y) R (.inl a)) = 0 := fun y a => by rw [v_inl, fm_up, fm_apx]; ring
  have vr : ∀ y (a : {a : I // a ∉ R}), fm (-1) (m y) (-1) (1, we (F y) (m y) R (.inr a)) = m y (1, F y a.1) + m y (1, F y a.1) := fun y a => by rw [v_inr, fm_up, fm_apx]; ring
  have zr : ∀ y v, fm (-1) (m y) (-1) (1, we (F y) (m y) R v) = 0 ↔ v ∈ Set.range (Sum.inl : I → Wn R) := by
    rintro y (a | a)
    · exact iff_of_true (vl y a) ⟨a, rfl⟩
    · have := (H.bs y).pos a.2
      exact iff_of_false (by rw [vr]; linarith) (by simp)
  have neg : ∀ {f : Y → ℝ}, Reg co f → Reg co fun y => -f y := fun {f} h => by
    simpa using PT4.GConv.reg_mul (reg_const co (-1)) h
  refine ⟨fun y => ?_, fun y y' => comb_we (H.bs y) (H.bs y') (H.comb y y'), fun y y' h => H.det y y' (((face_we (H.bs y)).move h).unique (face_we (H.bs y')) (H.bs y).poly (H.bs y').poly), fun y => irr_we (H.bs y) (H.irr y), ?_, ?_⟩
  · obtain ⟨a, b, ha, hb, ab⟩ := (H.bs y).two
    refine ⟨poly_we (H.bs y), ?_, zr y, fun g hg => uq_facet (H.bs y).poly (face_we (H.bs y)) (zr y) g hg ⟨.inr ⟨a, ha⟩, by simp⟩, .inr ⟨a, ha⟩, .inr ⟨b, hb⟩, by simp, by simp, by simpa using ab⟩
    rintro (c | c)
    · rw [vl]
    · have := (H.bs y).pos c.2
      rw [vr]; linarith
  · rintro (a | a) k <;> refine Fin.lastCases ?_ (fun k => ?_) k
    · simpa [we] using H.regm a
    · simpa [we] using H.reg a k
    · simpa [we] using neg (H.regm a.1)
    · simpa [we] using H.reg a.1 k
  · rintro (a | a)
    · simp only [vl]; simpa using reg_const co 0
    · simp only [vr]; exact (H.regm a.1).add' (H.regm a.1)

/-- the polygons -/
theorem fam_two {ν : Type} [Fintype ν] (S : Set (ν → ℝ)) : Fam (Subtype.val : S → ν → ℝ) (fun y => Gp y.1) (fun _ => me) (R01 (2 * Fintype.card ν + 4)) := by
  have c1 : Reg (Subtype.val : S → ν → ℝ) fun _ => (1 : ℝ) := by simpa using reg_const (Subtype.val : S → ν → ℝ) 1
  have sq : ∀ i, Reg (Subtype.val : S → ν → ℝ) fun y => 1 + y.1 i ^ 2 := fun i => c1.add' (PT4.GConv.reg_pow (reg_coord _ i) 2)
  have tr : ∀ j, Reg (Subtype.val : S → ν → ℝ) fun y => tt y.1 j := fun j => by
    have g : Reg (Subtype.val : S → ν → ℝ) fun y => gg y.1 j := by
      unfold gg
      split_ifs with h h
      · exact (reg_coord _ _).div' (sq _) fun y => by positivity
      · exact c1.div' (sq _) fun y => by positivity
      · simpa using reg_const (Subtype.val : S → ν → ℝ) 0
    have := (reg_const (Subtype.val : S → ν → ℝ) (j : ℚ)).add' (g.div' (reg_const (Subtype.val : S → ν → ℝ) 4) fun y => by norm_num)
    simpa [tt] using this
  refine ⟨fun y => gp_bs y.1, fun y y' => gp_comb y.1 y'.1, fun y y' h => Subtype.ext (gp_det h), fun y => gp_irr y.1, fun j i => ?_, fun j => ?_⟩
  · fin_cases i
    · exact tr j
    · simpa [Gp, pr] using PT4.GConv.reg_pow (tr j) 2
  · have h1 : Reg (Subtype.val : S → ν → ℝ) fun y => tt y.1 j - 1 := by simpa [sub_eq_add_neg] using (tr j).add' (reg_const _ (-1))
    simpa only [me_val] using PT4.GConv.reg_mul (tr j) h1

/-- a family in each dimension `D ≥ 2`, over each set of parameters -/
theorem fam_exists {ν : Type} [Finite ν] (S : Set (ν → ℝ)) (D : ℕ) (hD : 2 ≤ D) :
    ∃ (I : Type) (_ : Fintype I) (F : S → I → Fin D → ℝ) (m : S → E D →ₗ[ℝ] ℝ) (R : Set I), Fam (Subtype.val : S → ν → ℝ) F m R := by
  have := Fintype.ofFinite ν
  induction D, hD using Nat.le_induction with
  | base => exact ⟨_, inferInstance, _, _, _, fam_two S⟩
  | succ D _ ih =>
    obtain ⟨I, fI, F, m, R, H⟩ := ih
    exact ⟨_, Fintype.ofFinite _, _, _, _, H.step⟩

/-! ## 3. The form of a facet is continuous -/

/-- if the vertices of the polytopes `Q y` move continuously, then the form of the facet `e`, with the value `1` at one vertex outside the facet, is continuous -/
theorem facet_form {Y I V : Type} [TopologicalSpace Y] [Finite V] {D : ℕ} {F : Y → I → Fin D → ℝ} {Q : Y → V → Fin (D + 1) → ℝ} {e : I → V} (hF : ∀ y, IsPolytope (F y)) (f : ∀ y, FaceAs (F y) (Q y) e)
    (cQ : ∀ a, Continuous fun y => Q y a) (v0 : V) (hv : v0 ∉ Set.range e) :
    ∃ m : Y → E (D + 1) →ₗ[ℝ] ℝ, (∀ y a, 0 ≤ m y (1, Q y a) ∧ (m y (1, Q y a) = 0 ↔ a ∈ Set.range e)) ∧ ∀ a, Continuous fun y => m y (1, Q y a) := by
  choose g g1 g2 using fun y => (face_iff _ _).1 (f y).2.1
  have gz : ∀ y a, g y (1, Q y a) = 0 ↔ a ∈ Set.range e := fun y a => by rw [g2 y]; rfl
  have g0 : ∀ y, 0 < g y (1, Q y v0) := fun y => lt_of_le_of_ne (g1 y v0) fun h => hv ((gz y v0).1 h.symm)
  refine ⟨fun y => (g y (1, Q y v0))⁻¹ • g y, fun y a => ⟨mul_nonneg (inv_nonneg.2 (g0 y).le) (g1 y a), ?_⟩, fun a => continuous_iff_continuousAt.2 fun y0 => ?_⟩
  · show (g y (1, Q y v0))⁻¹ * g y (1, Q y a) = 0 ↔ _
    rw [mul_eq_zero, or_iff_right (inv_ne_zero (g0 y).ne'), gz]
  -- D + 1 vertices of the facet with independent vectors at y0
  have rk : finrank ℝ (E (D + 1)) = D + 2 := PT4Fin.finrank_Eh (D + 1)
  obtain ⟨b, hb⟩ : ∃ b : Fin (D + 1) → I, LinearIndependent ℝ fun k => ((1, Q y0 (e (b k))) : E (D + 1)) := by
    obtain ⟨-, -, φ, c, φi, hc⟩ := f y0
    obtain ⟨b, hb⟩ := PT4.GConv.sel (n := D + 1) (fun i => ((1, F y0 i) : E D)) (by
      rw [show Submodule.span ℝ (Set.range fun i => ((1, F y0 i) : E D)) = ⊤ from PT4Fin.span_of_affine (F y0) (hF y0).1, finrank_top, PT4Fin.finrank_Eh])
    refine ⟨b, ?_⟩
    have h1 := (hb.map' φ (LinearMap.ker_eq_bot.2 φi))
    have hp : ∀ i, c i ≠ 0 := fun i => (hc i).1.ne'
    have hq : ∀ i, φ (1, F y0 i) = c i • ((1, Q y0 (e i)) : E (D + 1)) := fun i => (hc i).2
    have h2 := h1.units_smul fun k => (Units.mk0 (c (b k)) (hp (b k)))⁻¹
    convert h2 using 1
    funext k
    show _ = ((Units.mk0 (c (b k)) (hp (b k)))⁻¹ : ℝˣ) • φ (1, F y0 (b k))
    rw [hq, Units.smul_def, smul_smul, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ (hp _), one_smul]
  let B : Basis (Fin (D + 2)) ℝ (E (D + 1)) := finBasisOfFinrankEq ℝ _ rk
  let u : Y → Fin (D + 1) → E (D + 1) := fun y k => (1, Q y (e (b k)))
  let L : Y → E (D + 1) →ₗ[ℝ] ℝ := fun y => { toFun := fun z => B.det (Matrix.vecCons z (u y)), map_add' := fun z z' => MultilinearMap.cons_add B.det.toMultilinearMap (u y) z z', map_smul' := fun t z => MultilinearMap.cons_smul B.det.toMultilinearMap (u y) t z }
  have Lv : ∀ y z, L y z = B.det (Matrix.vecCons z (u y)) := fun _ _ => rfl
  -- the determinant is a multiple of the form
  have ker : ∀ y z, g y z = 0 → L y z = 0 := fun y z hz => by
    rw [Lv]
    refine AlternatingMap.map_linearDependent _ _ fun li => ?_
    have top := li.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, rk])
    have : g y = 0 := LinearMap.ext_on_range top fun k => by
      refine Fin.cases ?_ (fun k => ?_) k
      · simpa using hz
      · simpa [u] using (gz y (e (b k))).2 ⟨_, rfl⟩
    have h := g0 y; rw [this] at h; exact lt_irrefl _ h
  have prop : ∀ y z, L y z * g y (1, Q y v0) = g y z * L y (1, Q y v0) := fun y z => by
    have := ker y (g y (1, Q y v0) • z - g y z • (1, Q y v0)) (by rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring)
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
    linarith
  have cL : ∀ a, Continuous fun y => L y (1, Q y a) := fun a => by
    have e1 : ∀ y, L y (1, Q y a) = (B.toMatrix (Matrix.vecCons ((1, Q y a) : E (D + 1)) (u y))).det := fun y => by rw [Lv, Basis.det_apply]
    simp only [e1]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    have cq : ∀ a, Continuous fun y => ((1, Q y a) : E (D + 1)) := fun a => continuous_const.prodMk (cQ a)
    have cB : Continuous (B.coord i) := LinearMap.continuous_of_finiteDimensional _
    refine Fin.cases ?_ (fun j => ?_) j
    · exact cB.comp (cq a)
    · exact cB.comp (cq (e (b j)))
  have n0 : L y0 (1, Q y0 v0) ≠ 0 := by
    have li : LinearIndependent ℝ (Matrix.vecCons ((1, Q y0 v0) : E (D + 1)) (u y0)) := by
      refine linearIndependent_finCons.2 ⟨hb, fun h => ?_⟩
      have : Submodule.span ℝ (Set.range (u y0)) ≤ LinearMap.ker (g y0) := by
        rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact (gz y0 (e (b k))).2 ⟨_, rfl⟩
      exact (g0 y0).ne' (this h)
    have top := li.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, rk])
    exact ((Basis.is_basis_iff_det B).1 ⟨li, top⟩).ne_zero
  have ev : ∀ᶠ y in nhds y0, L y (1, Q y v0) ≠ 0 := (cL v0).continuousAt.eventually_ne n0
  refine (((cL a).continuousAt (x := y0)).div (cL v0).continuousAt n0).congr (ev.mono fun y hy => ?_)
  show L y (1, Q y a) / L y (1, Q y v0) = (g y (1, Q y v0))⁻¹ * g y (1, Q y a)
  have := prop y (1, Q y a)
  have h0 := (g0 y).ne'
  field_simp
  linarith

/-! ## 4. The theorem -/

theorem one_not_reflection {d : ℕ} : ¬ NamelessShapes.Challenge.IsReflection (1 : NamelessShapes.Challenge.O d) := by
  rintro ⟨a, ha, h⟩
  have h1 : (Submodule.span ℝ {a})ᗮ.reflection a = -a := Submodule.reflection_orthogonalComplement_singleton_eq_neg a
  rw [← h] at h1
  have h2 : a = -a := h1
  have h3 : (2 : ℝ) • a = 0 := by rw [two_smul]; nth_rewrite 1 [h2]; exact neg_add_cancel a
  exact ha ((smul_eq_zero.1 h3).resolve_left two_ne_zero)

/-- each `d ≥ 5`, each non-empty basic set and each `N` -/
theorem fixing_mirror {d : ℕ} (hd : 5 ≤ d) {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (hS : NamelessShapes.Challenge.IsBasic S) (hn : S.Nonempty) (N : ℕ) : FixingMirror d S N := by
  classical
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 + 1 := ⟨d - 2, by omega⟩
  obtain ⟨I, fI, F, m0, R, H⟩ := fam_exists S D (by omega)
  obtain ⟨y0⟩ : Nonempty S := hn.to_subtype
  let _ : MulAction Unit S := { smul := fun _ y => y, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  let _ : MulAction Unit Unit := { smul := fun _ y => y, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have hb : NamelessShapes.Challenge.ActsByBasicMaps Unit S := NamelessShapes.Remarks.ActsByPolynomials.basic hS fun _ => ⟨fun i => MvPolynomial.X i, fun y i => (MvPolynomial.aeval_X _ i).symm⟩
  obtain ⟨V, fV, v, s, Θ, W, e, h1, h2, h3, -, -, h4⟩ := NamelessShapes.Solution.theorem_D (D + 1) (by omega) Unit 1 (fun _ _ _ => rfl) ν S hS hn hb (fun _ _ h => absurd h one_not_reflection)
    Unit (fun _ _ _ => rfl) (fun _ => I) (fun _ => D) (fun _ => F y0) (fun _ => Nat.lt_succ_self D) (fun _ => (H.bs y0).poly) (fun _ y => ⟨F y, (H.bs y).poly, H.comb y0 y⟩) (fun _ i a => H.reg i a)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (max N (Fintype.card I + 1))
  have f : ∀ y, FaceAs (F y) (W y).1 (e ()) := fun y => by
    have := h4 (W y) ()
    rw [h3.inClass, Homeomorph.apply_symm_apply] at this
    exact this
  have cQ : ∀ a, Continuous fun y => (W y).1 a := fun a => (continuous_apply a).comp (continuous_subtype_val.comp h3.continuous)
  have two : ∃ a b, a ∉ Set.range (e ()) ∧ b ∉ Set.range (e ()) ∧ a ≠ b := by
    have k1 : (Finset.univ.image (e ())).card ≤ Fintype.card I := Finset.card_image_le
    have k2 : 1 < (Finset.univ.image (e ()))ᶜ.card := by
      rw [Finset.card_compl]; have := lt_of_le_of_lt (le_max_right N _) h1; omega
    obtain ⟨a, ha, b, hb, ab⟩ := Finset.one_lt_card.1 k2
    refine ⟨a, b, ?_, ?_, ab⟩
    · rintro ⟨i, rfl⟩; simp at ha
    · rintro ⟨i, rfl⟩; simp at hb
  obtain ⟨v0, hv0⟩ : ∃ v0, v0 ∉ Set.range (e ()) := two.imp fun a h => h.choose_spec.1
  obtain ⟨m, hm, cm⟩ := facet_form (fun y => (H.bs y).poly) f cQ v0 hv0
  have cc : ∀ y y', IsCombIso (W y).1 (W y').1 (Equiv.refl V) := fun y y' => comb_trans (comb_symm (W y).2.2) (W y').2.2
  -- the class of a polytope with the faces of v
  have rig : ∀ (w : NamelessShapes.Challenge.Realization v) (y : S), Θ (NamelessShapes.Challenge.cls w) = y ↔ IsProjIso (W y).1 w.1 (Equiv.refl V) := fun w y => by
    rw [← Homeomorph.eq_symm_apply, ← h3.inClass, eq_comm]; exact NamelessShapes.Remarks.cls_eq
  have ns : ∀ y, NoSym (W y).1 := fun y σ hσ => by
    have h5 : IsCombIso v v σ := by
      have := comb_trans (comb_trans (W y).2.2 hσ) (comb_symm (W y).2.2); exact this
    obtain ⟨g, hg⟩ := s.surjective ⟨σ, h5⟩
    have : (s g).1 = 1 := by rw [show g = 1 from rfl, map_one]; rfl
    rw [hg] at this; exact this
  have wf := wf_facet (fun y => (H.bs y).poly) H.irr H.det (fun y => (W y).2.1) cc (fun y w hw hc => ⟨_, (rig ⟨w, hw, comb_trans (W y).2.2 hc⟩ _).1 rfl⟩) ns f hm two
  let T : Cls (W y0).1 ≃ₜ Cls v :=
    { toFun := Quotient.lift (fun w : Real (W y0).1 => cl (⟨w.1, w.2.1, comb_trans (W y0).2.2 w.2.2⟩ : Real v)) fun _ _ h => cl_eq.2 h
      invFun := Quotient.lift (fun w : Real v => cl (⟨w.1, w.2.1, comb_trans (comb_symm (W y0).2.2) w.2.2⟩ : Real (W y0).1)) fun _ _ h => cl_eq.2 h
      left_inv := by rintro ⟨w⟩; rfl
      right_inv := by rintro ⟨w⟩; rfl
      continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp (Continuous.subtype_mk continuous_subtype_val _))
      continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp (Continuous.subtype_mk continuous_subtype_val _)) }
  exact wedge_mir wf y0 cQ cm (T.trans Θ) (fun w y => rig ⟨w.1, w.2.1, comb_trans (W y0).2.2 w.2.2⟩ y) (lt_of_le_of_lt (le_max_left _ _) h1)

end NamelessShapes.MirrorWedge

namespace NamelessShapes.Reflections

open Module Set
open NamelessShapes.Challenge NamelessShapes.Remarks NamelessShapes.MirrorWedge

/-- if an isometry carries one realization in each class to itself and acts on the names as `s`, then `s` fixes each class with names -/
theorem fixes_classes {d : ℕ} {V : Type} {v : V → Fin d → ℝ} {S : Type} [TopologicalSpace S] {s : Equiv.Perm V} {r : O d} {Θ : ShapeSpace v ≃ₜ S} {W : S → Realization v}
    (h1 : ∀ y, cls (W y) = Θ.symm y) (h2 : ∀ y a, r (point ((W y).1 a)) = point ((W y).1 (s a))) (w w' : Realization v) (h : IsRenamed s w w') : cls w' = cls w := by
  have e := (h1 (Θ (cls w))).trans (Θ.symm_apply_apply _)
  refine Eq.trans (cls_eq.2 ?_).symm e
  obtain ⟨g, k, hk⟩ := cls_eq.1 e
  let T1 : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] (Fin d → ℝ) := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  let R : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ)) := LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) (T1.symm.trans (r.toLinearEquiv.trans T1))
  have hR : ∀ a, R (1, (W (Θ (cls w))).1 a) = (1, (W (Θ (cls w))).1 (s a)) := fun a => Prod.ext rfl (congrArg T1 (h2 _ a))
  refine ⟨R.symm.trans g, fun b => k (s.symm b), fun b => ?_⟩
  obtain ⟨a, rfl⟩ := s.surjective b
  have h3 := h a
  refine ⟨(hk _).1, ?_⟩
  show _ = k (s.symm (s a)) • _
  rw [LinearEquiv.trans_apply, ← hR, LinearEquiv.symm_apply_apply, Equiv.symm_apply_apply, (hk a).2, Equiv.refl_apply, Equiv.refl_apply, h3]

/-- two reflections in `O(d)` are conjugate -/
theorem reflections_conjugate {d : ℕ} {r r₀ : O d} (h : IsReflection r) (h₀ : IsReflection r₀) : ∃ g : O d, ∀ x, g (r x) = r₀ (g x) := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := h₀
  have na : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have nb : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 hb
  have e : ‖‖b‖ • a‖ = ‖‖a‖ • b‖ := by rw [norm_smul, norm_smul, norm_norm, norm_norm, mul_comm]
  refine ⟨(Submodule.span ℝ {‖b‖ • a - ‖a‖ • b})ᗮ.reflection, fun x => ?_⟩
  have hg : (Submodule.span ℝ {‖b‖ • a - ‖a‖ • b})ᗮ.reflection (‖b‖ • a) = ‖a‖ • b := Submodule.reflection_sub e
  generalize (Submodule.span ℝ {‖b‖ • a - ‖a‖ • b})ᗮ.reflection = g at hg ⊢
  have ga : g a = (‖a‖ / ‖b‖) • b := by
    rw [map_smul] at hg
    rw [div_eq_inv_mul, ← smul_smul, ← hg, smul_smul, inv_mul_cancel₀ nb, one_smul]
  have ip : inner ℝ b (g x) = ‖b‖ / ‖a‖ * inner ℝ a x := by
    rw [← g.inner_map_map a x, ga, real_inner_smul_left]; field_simp
  have f : ∀ (c z : EuclideanSpace ℝ (Fin d)), (Submodule.span ℝ {c})ᗮ.reflection z = z - (2 * (inner ℝ c z / ‖c‖ ^ 2)) • c := fun c z => by
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, neg_sub, two_mul, add_smul, two_smul]; rfl
  rw [f, f, map_sub, map_smul, ga, ip, smul_smul]
  congr 2
  field_simp

/-- an isometry of `ℝ^d` takes a realization to a realization in the same class -/
theorem turned {d : ℕ} {V : Type} [Finite V] {v : V → Fin d → ℝ} (g : O d) (w : Realization v) :
    ∃ w' : Realization v, cls w' = cls w ∧ ∀ a, w'.1 a = coordMap g (w.1 a) := by
  have := Fintype.ofFinite V
  let T1 : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] (Fin d → ℝ) := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  let R : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ)) := LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) (T1.symm.trans (g.toLinearEquiv.trans T1))
  have pr : IsProjIso w.1 (fun a => coordMap g (w.1 a)) (Equiv.refl V) := ⟨R, fun _ => 1, fun a => ⟨one_pos, by rw [one_smul]; rfl⟩⟩
  have cb : IsCombIso w.1 (fun a => coordMap g (w.1 a)) (Equiv.refl V) := PT4.G.proj_comb pr
  have po : IsPolytope fun a => coordMap g (w.1 a) := by
    refine ⟨PT4Fin.affine_of_span _ ?_, PT4Fin.convexIndependent_of_faces _ fun a => ?_⟩
    · have h2 : (Set.range fun a => ((1, coordMap g (w.1 a)) : ℝ × (Fin d → ℝ))) = (R : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ))) '' Set.range fun a => ((1, w.1 a) : ℝ × (Fin d → ℝ)) := by
        rw [← Set.range_comp]; rfl
      have h3 : Submodule.span ℝ (Set.range fun a => ((1, w.1 a) : ℝ × (Fin d → ℝ))) = ⊤ := PT4Fin.span_of_affine w.1 w.2.1.1
      show Submodule.span ℝ (Set.range fun a => ((1, coordMap g (w.1 a)) : ℝ × (Fin d → ℝ))) = ⊤
      rw [h2, ← Submodule.map_span, h3, Submodule.map_top, LinearEquiv.range]
    · have := (cb {a}).1 (PT4Fin.face_vertex w.1 w.2.1.2 a)
      rwa [Set.image_singleton] at this
  exact ⟨⟨_, po, PT4.G.comb_trans w.2.2 cb⟩, (cls_eq.2 pr).symm, fun _ => rfl⟩

/-- **Words.** Let `d ≥ 5`, let `S` be a non-empty basic set, `r` a reflection in `O(d)` and `N` a natural number. There are a `d`-polytope `P` (`v`) with more than `N` vertices whose automorphisms are exactly `1` and one permutation `s ≠ 1`, a homeomorphism `Θ : M(P) → S`,
and realizations `W(y)` in the class `Θ⁻¹(y)`, continuous in `y`, such that `r` takes the vertex `a` of `W(y)` to the vertex `s(a)` of `W(y)` for all `y` and `a`. The automorphism `s` fixes each class with names.

**Hand proof.** Take a family `F(y)` of `(d-2)`-polytopes over `S` with one face lattice whose class determines `y` and whose vertices leave no freedom in the factors. Theorem D in dimension `d-1 ≥ 4`, for the trivial group and one marked face, gives a `(d-1)`-polytope `Q` with no automorphism other than `1` and with realizations `Q(y)`,
in which a facet has the shape `F(y)`. Let `m_y` be the form of this facet, with the value `1` at one vertex outside it. The wedge `W(y) = {(x,t) : x ∈ Q(y), |t| ≤ m_y(x)}` has the facets `Q⁺`, `Q⁻` on `t = ± m_y(x)` and one facet over each other facet of `Q`, so its face lattice does not depend on `y`; the reflection `t ↦ -t` exchanges `Q⁺` and `Q⁻`.
In each realization `w` the facets `Q⁺`, `Q⁻` are realizations of `Q` with a common facet, so they belong to the same `y`, and there are linear maps `φ⁺`, `φ⁻` from the vectors of `Q(y)` to those of the two facets. They agree on the common facet after a scaling, so `φ⁺ - φ⁻ = m_y(·) h`, and `(x,t) ↦ (φ⁺(x) + φ⁻(x))/2 + (t/2) h` shows `w ∼ W(y)`.
An automorphism that takes `Q⁺` to a facet over `Z` would give, by conjugation of `s`, an automorphism of `Q` other than `1`; so an automorphism or its product with `s` preserves `Q⁺`, and it is `1` on `Q⁺` and on `Q⁻`. All reflections in `O(d)` are conjugate, so `r` can be prescribed. The classes are fixed because `s` acts on `W(y)` as an isometry.

**Fidelity.** SAME as Theorem 8.11 without its last sentence (`d = 4`), which is `mirror_fixes_shapes_not_four`. "In the class `Θ⁻¹(y)`" is `cls (W y) = Θ.symm y`; the last clause says that a realization and the realization with the names changed by `s` have the same class. The paper takes a cyclic polytope with moved vertices for `F(y)`, this file wedges over a polygon. -/
theorem mirror_fixes_shapes (d : ℕ) (hd : 5 ≤ d) (ν : Type) [Finite ν] (S : Set (ν → ℝ)) (hS : IsBasic S) (hn : S.Nonempty) (r : O d) (hr : IsReflection r) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : Equiv.Perm V) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v),
      N < Fintype.card V ∧ IsPolytope v ∧ s ≠ 1 ∧ (∀ σ : Equiv.Perm V, IsCombIso v v σ ↔ σ = 1 ∨ σ = s) ∧ Continuous W ∧ (∀ y, cls (W y) = Θ.symm y) ∧
      (∀ y a, r (point ((W y).1 a)) = point ((W y).1 (s a))) ∧ ∀ w w' : Realization v, IsRenamed s w w' → cls w' = cls w := by
  obtain ⟨V, fV, v, s, r₁, Θ, W, h1, h2, h3, h4, h5, h6, h7, h8⟩ := fixing_mirror hd hS hn N
  obtain ⟨g, hg⟩ := reflections_conjugate h5 hr
  choose W' c1 c2 using fun y => turned g (W y)
  have p : ∀ y a, point ((W' y).1 a) = g (point ((W y).1 a)) := fun y a => by rw [c2, coordMap_point]
  have h7' : ∀ y, cls (W' y) = Θ.symm y := fun y => (c1 y).trans (h7 y)
  have h8' : ∀ y a, r (point ((W' y).1 a)) = point ((W' y).1 (s a)) := fun y a => by rw [p, p, ← hg, h8]
  have h6' : Continuous W' := continuous_induced_rng.2 (by
    rw [show (Subtype.val ∘ W') = fun y a => coordMap g ((W y).1 a) from funext fun y => funext fun a => c2 y a]
    exact continuous_pi fun a => (AffineMap.continuous_of_finiteDimensional _).comp ((continuous_apply a).comp (continuous_subtype_val.comp h6)))
  exact ⟨V, fV, v, s, Θ, W', h1, h2, h3, h4, h6', h7', h8', fixes_classes h7' h8'⟩

/-- **Words.** Dimension four: let `S` be a non-empty compact space and `N ≥ 9`. There are no 4-polytope `P` with more than `N` vertices, homeomorphism `M(P) → S`, permutation `s` of the names, reflection `r` in `O(4)` and realizations `W(y)`, `y ∈ S`, such that `r` takes the vertex `a` of `W(y)` to the vertex `s(a)`.

**Hand proof.** The reflection takes the set of the vertices of `W(y)` onto itself, and the component of its class is compact, because `M(P)` is compact. By `mirror_compact_four` the polytope has at most nine vertices.

**Fidelity.** STRONGER than the last sentence of Theorem 8.11: `S` is any compact space, and neither the group of automorphisms nor the class of `W(y)` nor the continuity of `W` is used. -/
theorem mirror_fixes_shapes_not_four (S : Type) [TopologicalSpace S] [CompactSpace S] [Nonempty S] (N : ℕ) (hN : 9 ≤ N) :
    ¬ ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (s : Equiv.Perm V) (r : O 4) (_ : ShapeSpace v ≃ₜ S) (W : S → Realization v),
      N < Fintype.card V ∧ IsPolytope v ∧ IsReflection r ∧ ∀ y a, r (point ((W y).1 a)) = point ((W y).1 (s a)) := by
  rintro ⟨V, fV, v, s, r, Θ, W, h1, h2, h3, h4⟩
  have : CompactSpace (ShapeSpace v) := Θ.symm.compactSpace
  obtain ⟨y⟩ := ‹Nonempty S›
  have pi : Function.Injective (point (d := 4)) := (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.injective
  have mv : ∀ a, coordMap r ((W y).1 a) = (W y).1 (s a) := fun a => pi (by rw [coordMap_point, h4])
  have := (mirror_compact_four v h2 (W y) (coordMap r) (coordMap_reflection h3) (by
    ext x; constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨_, (mv a).symm⟩
    · rintro ⟨a, rfl⟩; exact ⟨_, ⟨s.symm a, rfl⟩, by rw [mv, Equiv.apply_symm_apply]⟩) isClosed_connectedComponent.isCompact).2.2
  omega

/-- **Words.** Let `d ≥ 5`, let `r` be a reflection in `O(d)`, and let `N` be a natural number. There is a projectively unique `d`-polytope with more than `N` vertices that has exactly two automorphisms, `1` and `s ≠ 1`, and `r` takes its vertex `a` to its vertex `s(a)`.

**Hand proof.** `mirror_fixes_shapes` for the set `S` with one point; take the realization `W(y)` for the polytope.

**Fidelity.** SAME as Corollary 8.12 (b). "Projectively unique" is written in both senses: each isomorphism of the face lattice to that of a polytope is induced by a projective map, and the shape space with names has one point. -/
theorem mirror_unique (d : ℕ) (hd : 5 ≤ d) (r : O d) (hr : IsReflection r) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : Equiv.Perm V), N < Fintype.card V ∧ IsPolytope v ∧ ProjectivelyUnique v ∧ Nat.card (ShapeSpace v) = 1 ∧
      s ≠ 1 ∧ (∀ σ : Equiv.Perm V, IsCombIso v v σ ↔ σ = 1 ∨ σ = s) ∧ ∀ a, r (point (v a)) = point (v (s a)) := by
  obtain ⟨V, fV, v, s, Θ, W, h1, h2, h3, h4, -, -, h8, -⟩ := mirror_fixes_shapes d hd Empty Set.univ ⟨∅, ∅, by ext x; simp⟩ ⟨default, trivial⟩ r hr N
  let y0 : (Set.univ : Set (Empty → ℝ)) := ⟨default, trivial⟩
  have c : ∀ Z, IsFace v Z ↔ IsFace (W y0).1 Z := fun Z => by have := (W y0).2.2 Z; simpa using this
  have ce : ∀ σ : Equiv.Perm V, IsCombIso (W y0).1 (W y0).1 σ ↔ IsCombIso v v σ := fun σ => forall_congr' fun Z => by rw [c, c]
  have one : Subsingleton (ShapeSpace v) := Θ.toEquiv.subsingleton
  have one' : Subsingleton (ShapeSpace (W y0).1) := ⟨by
    rintro ⟨w⟩ ⟨w'⟩
    have t : ∀ w : Realization (W y0).1, IsCombIso v w.1 (Equiv.refl V) := fun w Z => (c Z).trans (w.2.2 Z)
    have q : IsProjIso w.1 w'.1 (Equiv.refl V) := (cls_eq (w := (⟨w.1, w.2.1, t w⟩ : Realization v)) (w' := (⟨w'.1, w'.2.1, t w'⟩ : Realization v))).1 (Subsingleton.elim _ _)
    exact cls_eq.2 q⟩
  exact ⟨V, fV, (W y0).1, s, h1, (W y0).2.1, unique_of_one_class (W y0).2.1 one', Nat.card_eq_one_iff_unique.2 ⟨one', ⟨cls ⟨(W y0).1, (W y0).2.1, fun Z => by simp⟩⟩⟩,
    h3, fun σ => (ce σ).trans (h4 σ), h8 y0⟩

/-- **Words.** A projectively unique 4-polytope that an affine reflection takes onto itself has at most nine vertices.

**Hand proof.** The shape space is a point, so it is compact; use `mirror_compact_four`.

**Fidelity.** SAME as the last sentence of Corollary 8.12. The reflection may be oblique. -/
theorem mirror_unique_four {V : Type} [Fintype V] (v : V → Fin 4 → ℝ) (hv : IsPolytope v) (hu : ProjectivelyUnique v) (T : (Fin 4 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ)) (hT : IsAffineReflection T)
    (hs : T '' Set.range v = Set.range v) : Fintype.card V ≤ 9 := by
  have : Subsingleton (ShapeSpace v) := PT4.M4.one_class hu
  exact (mirror_compact_four v hv ⟨v, hv, fun Z => by simp⟩ T hT hs (Set.subsingleton_of_subsingleton.isCompact)).2.2

/-- **Words.** Let `d ≥ 5`, let `G = {1, r}` be the group of order two that a reflection `r` in `O(d)` generates, and let `G` act trivially on a non-empty basic set `S`. For each `N` there are `P` with more than `N` vertices and `s`, `Θ`, `W` with the properties (i) and (ii) of Theorem D. So the condition (1.1) is not necessary if the action is not faithful.

**Hand proof.** Take the polytope of `mirror_fixes_shapes` and let `s(r)` be its automorphism `s`. (i) holds because `s` fixes each class, (ii) because `r` takes `W(y)_a` to `W(y)_{s(a)}`.

**Fidelity.** SAME as Corollary 8.12 (a). That (1.1) does not hold is no clause of its own: the reflection fixes each point of the non-empty set `S`. The group of order two is `ℤˣ = {1,-1}`, with the homomorphism `ρ` that takes `-1` to the reflection; `ρ` is injective, because a reflection is not `1`. -/
theorem mirror_trivial_action (d : ℕ) (hd : 5 ≤ d) (ν : Type) [Finite ν] (S : Set (ν → ℝ)) (hS : IsBasic S) (hn : S.Nonempty) (N : ℕ) [MulAction ℤˣ S] (ht : ∀ (g : ℤˣ) (y : S), g • y = y)
    (ρ : ℤˣ →* O d) (hρ : IsReflection (ρ (-1))) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : ℤˣ ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v),
      N < Fintype.card V ∧ IsPolytope v ∧ IsEquivariant ρ v s Θ W := by
  obtain ⟨V, fV, v, s, Θ, W, h1, h2, h3, h4, h6, h7, h8, h9⟩ := mirror_fixes_shapes d hd ν S hS hn _ hρ N
  have ne : (-1 : ℤˣ) ≠ 1 := by decide
  have ss : s * s = 1 := by
    have h : s⁻¹ = 1 ∨ s⁻¹ = s := (h4 _).1 ((Aut v).inv_mem (show s ∈ Aut v from (h4 s).2 (.inr rfl)))
    rcases h with h | h
    · exact absurd (inv_eq_one.1 h) h3
    · nth_rewrite 1 [← h]; exact inv_mul_cancel s
  let sg : Aut v := ⟨s, (h4 s).2 (.inr rfl)⟩
  have sgg : sg * sg = 1 := Subtype.ext ss
  have hom : ∀ {M : Type} [Group M] (x : M), x * x = 1 → ∃ f : ℤˣ →* M, f (-1) = x := fun {M} _ x hx =>
    ⟨{ toFun := fun g => if g = 1 then 1 else x
       map_one' := by simp
       map_mul' := fun g h => by
        rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl <;> simp [ne, hx] }, by simp [ne]⟩
  obtain ⟨f, hf⟩ := hom sg sgg
  have inj : ∀ {M : Type} [Group M] (f : ℤˣ →* M), f (-1) ≠ 1 → Function.Injective f := fun {M} _ f h => (injective_iff_map_eq_one f).2 fun g hg => (Int.units_eq_one_or g).resolve_right fun e => h (e ▸ hg)
  have fb : Function.Bijective f := by
    refine ⟨inj f fun h => h3 (congrArg Subtype.val (hf.symm.trans h)), fun σ => ?_⟩
    rcases (h4 σ.1).1 σ.2 with h | h
    · exact ⟨1, Subtype.ext (by rw [map_one, h]; rfl)⟩
    · exact ⟨-1, hf.trans (Subtype.ext h.symm)⟩
  refine ⟨V, fV, v, MulEquiv.ofBijective f fb, Θ, W, h1, h2, h6, h7, fun g w w' h => ?_, fun g y a => ?_⟩
  · rw [ht]
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [map_one] at h
      rw [show w' = w from Subtype.ext (funext h)]
    · exact congrArg Θ (h9 w w' fun a => by have := h a; rwa [show MulEquiv.ofBijective f fb (-1) = sg from hf] at this)
  · rw [ht]
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [map_one, map_one]; rfl
    · rw [show MulEquiv.ofBijective f fb (-1) = sg from hf]; exact h8 y a

end NamelessShapes.Reflections
