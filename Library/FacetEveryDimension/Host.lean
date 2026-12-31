/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Box
public import Library.FacetEveryDimension.Onewin
public import Library.FacetEveryDimension.Pol

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

`fam_lock`: let y be a list with forms that have the zero sets of all forms >= 0 on X s with a zero off the facet vectors. Choose one form f Z for each zero set Z. The members have the same such sets (one lattice), so f serves each member. The cells of ok give a plane of dimension 5 (`plane`) and by the lock of the family (B3) a member s' and a map on this plane. Then `lockSet` for s', with ZZ = the sets of facet vectors, gives the linear map. `hostList`: x s = theta (X s). The facet h0 = 0 has the zeros y f, because InnP is > 0 on the core and h0 < 0 at the further vectors; it is a facet, because the y f span h0 = 0 (`zero_on`). The second facet e has the zeros {y f : f in e} and g_e; a form that is 0 there is a h0 + b P e (`span2`), and h0 . g_e /= 0 gives a = 0. Then `served_of`.

Notes on the statements. No cited theorem.

=== STATEMENTS
* zero_on : a form that is 0 at the vertices of the face K is 0 on its plane
* fac_inn : a point inside of the facet
* hpoly_map : a linear image of the vertex list of a polytope
-/

/-! # Facet every dimension: host

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

namespace PT4.Dm.W

open PT4.Dm

open PT4.Dim (F5 FF Ix Base Vtx TL TL_base TL_pp TL_qq)

open PT4.Dim.K (GoodK RigFor Mx bv plane cell_vtx ok_valid)

open PT4.Cls (Inc1 PG Grid Same)

open PT4.Arith (pt side Ell)

section

variable {r nb : ℕ} {J C : Type} {d : Pd r J} {A : Dat r J nb} {W Δ B : ℕ} {q : J → C}

/-- a facet vector of the window -/
def IsC {n m : ℕ} {κ : Type} (i : Ix n m κ r (Kp r J ⊕ C)) : Prop := ∃ c, i = .l (.inr c)

end

section

variable {μ : ℕ} {I V : Type} [Fintype I] [Fintype V] {h0 : EV μ} {P : I → EV μ} {x : V → EV μ} {inc : V → I → Prop}

/-- a form that is 0 at the vertices of the face K is 0 on its plane -/
theorem zero_on (H : Verts h0 P x inc) (K : I → Prop) (y0 : EV μ) (h1 : h0 ⬝ᵥ y0 = 0) (h2 : ∀ e, K e → P e ⬝ᵥ y0 = 0) (h3 : ∀ e, ¬ K e → 0 < P e ⬝ᵥ y0)
    (D : EV μ) (hD : ∀ f, (∀ e, K e → inc f e) → D ⬝ᵥ x f = 0) (y : EV μ) (hy : h0 ⬝ᵥ y = 0) (hy' : ∀ e, K e → P e ⬝ᵥ y = 0) : D ⬝ᵥ y = 0 := by
  classical
  have key : ∀ y, h0 ⬝ᵥ y = 0 → (∀ e, 0 ≤ P e ⬝ᵥ y) → (∀ e, K e → P e ⬝ᵥ y = 0) → D ⬝ᵥ y = 0 := by
    intro y a b c
    obtain ⟨l, l0, rfl⟩ := H.gen y a b
    rw [dotProduct_sum]
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [dotProduct_smul, smul_eq_mul, mul_eq_zero]
    by_cases k : l f = 0
    · exact Or.inl k
    · refine Or.inr (hD f fun e he => (H.tab e f).2.1 ?_)
      have s := c e he
      rw [dotProduct_sum] at s
      have := (Finset.sum_eq_zero_iff_of_nonneg fun f _ => by rw [dotProduct_smul]; exact mul_nonneg (l0 f) (H.tab e f).1).1 s f (Finset.mem_univ _)
      rw [dotProduct_smul, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left k
  obtain ⟨s, s0, hs⟩ : ∃ s : ℝ, 0 < s ∧ ∀ e, ¬ K e → 0 ≤ P e ⬝ᵥ (y0 + s • y) := by
    have ev : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ e, ¬ K e → 0 < P e ⬝ᵥ (y0 + s • y) := nhdsWithin_le_nhds (Filter.eventually_all.2 fun e => by
      by_cases k : K e
      · exact Filter.Eventually.of_forall fun s h => absurd k h
      · have cn : Continuous fun s : ℝ => P e ⬝ᵥ (y0 + s • y) := by simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; fun_prop
        exact ((cn.tendsto 0).eventually (lt_mem_nhds (by simpa using h3 e k))).mono fun s h _ => h)
    obtain ⟨s, h, s0⟩ := (ev.and self_mem_nhdsWithin).exists
    exact ⟨s, s0, fun e he => (h e he).le⟩
  have a := key (y0 + s • y) (by rw [dotProduct_add, dotProduct_smul, h1, hy]; simp) (fun e => by
    by_cases k : K e
    · rw [dotProduct_add, dotProduct_smul, h2 e k, hy' e k]; simp
    · exact hs e k) fun e k => by rw [dotProduct_add, dotProduct_smul, h2 e k, hy' e k]; simp
  have b := key y0 h1 (fun e => by by_cases k : K e; exacts [(h2 e k).ge, (h3 e k).le]) h2
  rw [dotProduct_add, dotProduct_smul, b, zero_add, smul_eq_mul, mul_eq_zero] at a
  exact a.resolve_left s0.ne'

omit [Fintype V] in
/-- a point inside of the facet -/
theorem fac_inn (S : Star h0 P) (hI : Inc inc) : ∃ y, h0 ⬝ᵥ y = 0 ∧ ∀ e, 0 < P e ⬝ᵥ y := by
  classical
  choose y a b c using S.fac
  refine ⟨∑ e, y e, by rw [dotProduct_sum]; exact Finset.sum_eq_zero fun e _ => a e, fun e => ?_⟩
  rw [dotProduct_sum]
  obtain ⟨f, -⟩ := hI.ex e
  obtain ⟨e1, e2, ne, -, -⟩ := hI.two f
  obtain ⟨e', he'⟩ : ∃ e', e' ≠ e := by
    by_cases h : e1 = e
    · exact ⟨e2, fun h' => ne (h.trans h'.symm)⟩
    · exact ⟨e1, h⟩
  refine Finset.sum_pos' (fun e'' _ => ?_) ⟨e', Finset.mem_univ _, c e' e he'.symm⟩
  by_cases h : e'' = e
  · rw [h]; exact (b e).ge
  · exact (c e'' e (Ne.symm h)).le

end

/-- a linear image of the vertex list of a polytope -/
theorem hpoly_map {ι E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {x : ι → E} (h : PU6.HPoly x) (θ : E ≃ₗ[ℝ] F) : PU6.HPoly fun i => θ (x i) where
  span := by
    have : Set.range (fun i => θ (x i)) = θ '' Set.range x := by rw [← Set.range_comp]; rfl
    rw [this, ← LinearEquiv.coe_coe, Submodule.span_image, h.span, Submodule.map_top, LinearMap.range_eq_top]; exact θ.surjective
  pos := by obtain ⟨l, hl⟩ := h.pos; exact ⟨l.comp θ.symm.toLinearMap, fun i => by simpa using hl i⟩
  vert i := by obtain ⟨l, h1, h2⟩ := h.vert i; exact ⟨l.comp θ.symm.toLinearMap, by simpa using h1, fun j hj => by simpa using h2 j hj⟩

end PT4.Dm.W
