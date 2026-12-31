/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacesMeeting.Tops
public import Library.TwoPolygonsJoint.GlueTheorem
public import Library.FacesAnyDim.Glue
public import Library.TwoPolygonsJoint.Host
public import Library.TwoPolygonsJoint.Glue
public import Library.SymmetryExactAnyDim.Assembly

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

MfAff. affine polytopes and cones in every dimension. `hm v i` = the vector (1, v i).
`pol_aff`: the vectors (1, v i) of a polytope and one form for each facet are a double description (the text, there for d = 4, by the lemmas, which hold for each d). `real_iff`: w is a realization of v if and only if the vectors (1, w i) have forms with the table of v.

=== STATEMENTS
* pol_aff : The double description of a polytope with one form for each facet
-/

/-! # Glue blocks to chambers: affine cones

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Mf

open PT4.Dm

open PT4Fin hiding IsPolytope IsFace IsCombIso IsProjIso

open PT4.Sm2 (forms facet_gen small span_of_valid face_span)

open PT4.Du (Dc Cht Eqv rep')

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

/-- (t, p) as a vector of R^(m+1) -/
def chM (m : ℕ) : Eh m ≃ₗ[ℝ] EV (m + 1) where
  toFun p := Fin.cons p.1 p.2
  invFun z := (z 0, Fin.tail z)
  map_add' a b := by ext k; refine Fin.cases ?_ (fun j => ?_) k <;> simp
  map_smul' c a := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  left_inv p := by simp
  right_inv z := by simp

/-- the vector (1, v i) -/
def hm {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (i : V) : EV (d + 1) := Fin.cons 1 (v i)

theorem hm_cht {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Cht (hm v) v := ⟨chM d, fun _ => 1, fun i => ⟨one_pos, (one_smul ℝ _).symm⟩⟩

theorem pol_reix {n : ℕ} {ι φ ψ : Type} [Fintype ι] [Fintype φ] [Fintype ψ] {x : ι → EV n} {h : φ → EV n} (P : Pol x h) (e : ψ → φ) (ei : Function.Injective e) (es : Function.Surjective e) : Pol x fun f => h (e f) where
  nn f i := P.nn _ i
  pos := P.pos
  nz f := P.nz _
  kv i y hy := P.kv i y fun f hf => by obtain ⟨g, rfl⟩ := es f; exact hy g hf
  kf f y hy := P.kf _ y hy
  iv := P.iv
  jf f g c h := ei (P.jf _ _ c h)
  comp y hy := P.comp y fun f => by obtain ⟨g, rfl⟩ := es f; exact hy g

section

variable {V : Type} [Fintype V] {d : ℕ}

theorem pol_fct (v : V → Fin d → ℝ) (hv : IsPolytope v) [Fintype (Fct v)] : ∃ H : Fct v → EV (d + 1), Pol (hm v) H ∧ ∀ F i, H F ⬝ᵥ hm v i = 0 ↔ i ∈ F.1 := by
  classical
  let T := chM d
  have hT : ∀ i, T (hom v i) = hm v i := fun _ => rfl
  have hs := span_of_affine v hv.1
  obtain ⟨h, h1, h2⟩ := forms v
  choose H hH using fun F => rep' T (h F)
  let fs : Dual ℝ (Eh d) := LinearMap.fst ℝ ℝ (Fin d → ℝ)
  have fs1 : ∀ p, fs p = p.1 := fun p => rfl
  have ex : ∀ F : Fct v, ∃ j, j ∉ F.1 := fun F => by
    by_contra hc
    push Not at hc
    exact F.ne_univ v hs (Set.eq_univ_of_forall hc)
  have hz : ∀ F i, H F ⬝ᵥ hm v i = 0 ↔ i ∈ F.1 := fun F i => by rw [← hT, ← hH]; exact h2 F i
  have hn : ∀ F i, 0 ≤ H F ⬝ᵥ hm v i := fun F i => by rw [← hT, ← hH]; exact h1 F i
  have nz : ∀ F, ∃ i, 0 < H F ⬝ᵥ hm v i := fun F => by
    obtain ⟨j, hj⟩ := ex F
    exact ⟨j, lt_of_le_of_ne (hn F j) fun h0 => hj ((hz F j).1 h0.symm)⟩
  refine ⟨H, ⟨hn, ?_, nz, ?_, ?_, ?_, ?_, ?_⟩, hz⟩
  · obtain ⟨z, hz⟩ := rep' T fs
    exact ⟨z, fun i => by rw [← hT, ← hz]; exact one_pos⟩
  · intro i y hy
    have := face_span v hs h h1 h2 {i} (face_vertex v hv.2 i) (T.symm y) (fun F hF => by
      rw [hH, LinearEquiv.apply_symm_apply]
      exact hy F ((hz F i).2 (hF rfl)))
    rw [Set.image_singleton] at this
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
    refine ⟨c, ?_⟩
    rw [← hT, ← map_smul, hc, LinearEquiv.apply_symm_apply]
  · intro F y hy
    let gy : Dual ℝ (Eh d) := PT4.Du.fr y ∘ₗ T.toLinearMap
    have gy1 : ∀ p, gy p = y ⬝ᵥ T p := fun p => rfl
    obtain ⟨c, hc⟩ := form_unique _ F.2.2 (h F) gy (by
        intro h0
        obtain ⟨j, hj⟩ := nz F
        rw [← hT, ← hH, h0] at hj; exact lt_irrefl _ hj)
      (zero_on_span v F.1 (h F) fun i hi => (h2 F i).2 hi) (zero_on_span v F.1 _ fun i hi => hy i ((hz F i).2 hi))
    refine ⟨c, ?_⟩
    have e : ∀ p : EV (d + 1), (y - c • H F) ⬝ᵥ p = 0 := fun p => by
      have h3 := LinearMap.congr_fun hc (T.symm p)
      rw [gy1, LinearMap.smul_apply, hH, LinearEquiv.apply_symm_apply] at h3
      rw [sub_dotProduct, smul_dotProduct, h3, sub_self]
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 (e _))
  · intro i j c hc
    rw [← hT, ← hT, ← map_smul] at hc
    have h3 := T.injective hc
    have c1 : (1 : ℝ) = c * 1 := congrArg Prod.fst h3
    have h4 : v j = c • v i := congrArg Prod.snd h3
    rw [mul_one] at c1
    rw [← c1, one_smul] at h4
    exact hv.2.injective h4
  · intro F G c hc
    have c0 : c ≠ 0 := by
      rintro rfl
      obtain ⟨j, hj⟩ := nz G
      rw [hc, zero_smul, zero_dotProduct] at hj; exact lt_irrefl _ hj
    apply Subtype.ext
    ext i
    rw [← hz, ← hz, hc, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right c0]
  · intro y hy
    let y' := T.symm y
    have va := facet_gen v hs h h1 h2 y' (fun F => by rw [hH, LinearEquiv.apply_symm_apply]; exact hy F)
    have t0 : 0 ≤ y'.1 := va fs fun i => zero_le_one
    rcases t0.lt_or_eq with t1 | t1
    · have hm' : (y'.1)⁻¹ • y'.2 ∈ convexHull ℝ (Set.range v) := by
        refine mem_hull v _ fun g hg => ?_
        have e : ((1, (y'.1)⁻¹ • y'.2) : Eh d) = (y'.1)⁻¹ • y' := Prod.ext (inv_mul_cancel₀ t1.ne').symm rfl
        rw [e, map_smul, smul_eq_mul]
        exact mul_nonneg (inv_pos.2 t1).le (va g hg)
      have e0 : Set.range v = ((Finset.univ.image v : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by simp
      rw [e0, Finset.mem_convexHull'] at hm'
      obtain ⟨w, w0, w1, w2⟩ := hm'
      rw [Finset.sum_image fun a _ b _ h => hv.2.injective h] at w1 w2
      refine ⟨fun i => y'.1 * w (v i), fun i => mul_nonneg t1.le (w0 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))), ?_⟩
      have e : y' = ∑ i, (y'.1 * w (v i)) • hom v i := by
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_sum]
          show y'.1 = ∑ i, y'.1 * w (v i) * 1
          simp only [mul_one]; rw [← Finset.mul_sum, w1, mul_one]
        · rw [Prod.snd_sum]
          show y'.2 = ∑ i, (y'.1 * w (v i)) • v i
          simp only [mul_smul]; rw [← Finset.smul_sum, w2, smul_smul, mul_inv_cancel₀ t1.ne', one_smul]
      have e2 : y = T y' := (LinearEquiv.apply_symm_apply T y).symm
      have e3 := congrArg T e
      rw [map_sum] at e3
      rw [e2]
      exact e3.trans (Finset.sum_congr rfl fun i _ => map_smul T _ _)
    · have h3 := span_of_valid v ∅ (face_empty v) y' fun g g1 _ => by
        obtain ⟨e, he, h4⟩ := small (fun _ : V => (1 : ℝ)) (fun i => -g (hom v i)) fun i => ⟨zero_le_one, fun h0 => absurd h0 one_ne_zero⟩
        have h5 := va (fs - e • g) fun i => by
          have := h4 i
          rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
          show 0 ≤ (1 : ℝ) - _
          linarith
        rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, fs1, ← t1] at h5
        refine le_antisymm ?_ (va g g1)
        by_contra hc
        push Not at hc
        linarith [mul_pos he hc]
      rw [Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at h3
      refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
      have e2 : y = T y' := (LinearEquiv.apply_symm_apply T y).symm
      rw [e2, h3, map_zero]; simp

/-- the double description of a polytope with one form for each facet -/
theorem pol_aff (v : V → Fin d → ℝ) (hv : IsPolytope v) [Fintype {Z : Set V // IsFacet v Z}] : ∃ H : {Z : Set V // IsFacet v Z} → EV (d + 1), Pol (hm v) H ∧ ∀ F i, H F ⬝ᵥ hm v i = 0 ↔ i ∈ F.1 := by
  classical
  have : Fintype (Fct v) := Fintype.ofFinite _
  obtain ⟨H, P, tab⟩ := pol_fct v hv
  have hZ : ∀ F : Fct v, {i | H F ⬝ᵥ hm v i = 0} = F.1 := fun F => Set.ext fun i => tab F i
  have k := P.dc.facets (hm_cht v)
  choose e he using fun F : {Z : Set V // IsFacet v Z} => (k F.1).1 F.2
  have he' : ∀ F, (e F).1 = F.1 := fun F => (hZ _).symm.trans (he F)
  refine ⟨fun F => H (e F), pol_reix P e (fun F F' h => Subtype.ext (by rw [← he', ← he', h])) (fun F => ⟨⟨F.1, (k _).2 ⟨F, hZ F⟩⟩, Subtype.ext (he' _)⟩), fun F i => by rw [tab, he']⟩

variable {φ : Type} [Fintype φ]

end

end PT4.Mf
