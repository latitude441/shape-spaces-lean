/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ThreeFin.Stab
public import Library.Polar.Gen
public import Library.Mirror.FinFold

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
(`core`) Let a_j, j in J, span a space E of dimension D, #J <= D + 1, and let a'_j span E' of the same dimension. Call Z a valid zero set of a if some form f on E is >= 0 at all a_j and Z = {j : f(a_j) = 0}. Let a and a' have the same valid zero sets. Then a linear bijection g and numbers k_j > 0 exist with g(a_j) = k_j a'_j. Proof. If #J = D, both families are bases; k = 1. If #J = D + 1, there is one linear relation c of a, and one relation c' of a', each unique up to a factor, both not zero. A function y on J is the list of the values of a form exactly if sum c_j y_j = 0.
(Z1) c_j = 0 exactly if J - {j} is a valid zero set (take y = 1 at j, 0 elsewhere). (Z2) For c_j, c_k not 0: c_j c_k < 0 exactly if J - {j,k} is a valid zero set (take y_j = |c_k|, y_k = |c_j|). So c and c' have the same zeros and the same signs up to one common sign. Take i with c_i not 0 and k_j = (c'_j / c_j)(c_i / c'_i) > 0 where c_j is not 0, k_j = 1 elsewhere. Then sum c_j k_j a'_j = 0, so a_j -> k_j a'_j extends to a linear map; it is onto, so bijective. (`few_vertices`) a_j = (1, v_j) in R x R^d, D = d + 1: the valid zero sets are the faces, and these are the same for a second realization. (`few_facets`) a_F = the form of the facet F, in the dual space, D = d + 1. A form on the dual space is a point x, and "x >= 0 on all a_F" means that x is in the cone over the polytope, x = sum m_i (1, v_i), m_i >= 0 (`cone_comb`). So the valid zero sets are the sets {F : A in F}, A a set of vertices (`Cut.zs`): they are read off the incidences. The transposed map of g carries (1, v_i) to a point where the facets at i, and no others, are 0 in the second realization: a positive multiple of (1, w_i).

Notes on the statements. `Fct v` = faces of rank d = facets (PT4Fin.isFacet_iff). ProjectivelyUnique is the labelled form, for all realizations. No table, no cited theorem, no hypothesis but the listed ones.

=== STATEMENTS
* core, few_vertices, few_facets, Cut, zs, cone_comb, pu_of_refl, fct_same : Words. A d-polytope is given by the finite list of its vertices: points v_i of R^d in convex position (each point is a vertex, no point twice) that span R^d affinely; the index i is the name of the vertex. A face is the set of the names of the vertices on which an affine form that is >= 0 on all vertices is 0. A facet is a face of dimension d - 1. "v is projectively equivalent to w by s", s a bijection of the names: a projective map defined on the whole first polytope (positive factors) carries each v_i to w_s(i); reflections are allowed. v is projectively unique if for EVERY d-polytope w and EVERY isomorphism s of the face lattice of v onto that of w, v is projectively equivalent to w by s.
* factor : a family b that satisfies all linear relations of a spanning family a is a linear image of it
* one_rel : The relations of a spanning family with at most one element more than the dimension
-/

/-! # Dim three: few

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4Fin

export PU6 (IsPolytope IsFace IsCombIso IsProjIso ProjectivelyUnique dual_coord)

end PT4Fin

open Module

set_option linter.unusedSectionVars false

namespace PT4.Dim3

open PT4Fin PT4.Pu3

section core

variable {J E W : Type} [Fintype J] [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]

/-- a family b that satisfies all linear relations of a spanning family a is a linear image of it -/
theorem factor (a : J → E) (hs : Submodule.span ℝ (Set.range a) = ⊤) (b : J → W) (h : ∀ c : J → ℝ, ∑ j, c j • a j = 0 → ∑ j, c j • b j = 0) :
    ∃ g : E →ₗ[ℝ] W, ∀ j, g (a j) = b j := by
  classical
  let L : (J → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ a
  let L' : (J → ℝ) →ₗ[ℝ] W := Fintype.linearCombination ℝ b
  have hL : ∀ c, L c = ∑ j, c j • a j := fun c => Fintype.linearCombination_apply ℝ a c
  have hL' : ∀ c, L' c = ∑ j, c j • b j := fun c => Fintype.linearCombination_apply ℝ b c
  have hr : LinearMap.range L = ⊤ := by rw [Fintype.range_linearCombination]; exact hs
  obtain ⟨s, hs'⟩ := L.exists_rightInverse_of_surjective hr
  refine ⟨L' ∘ₗ s, fun j => ?_⟩
  have e1 : L (s (a j)) = a j := LinearMap.congr_fun hs' (a j)
  have e2 : L (Pi.single j 1) = a j := by rw [hL, Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_smul]) (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, one_smul]
  have e3 : L' (Pi.single j 1) = b j := by rw [hL', Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_smul]) (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, one_smul]
  have e4 : L (s (a j) - Pi.single j 1) = 0 := by rw [map_sub, e1, e2, sub_self]
  have e5 : L' (s (a j) - Pi.single j 1) = 0 := by rw [hL']; exact h _ (by rw [← hL]; exact e4)
  rw [map_sub, e3, sub_eq_zero] at e5
  exact e5

section one

variable (a : J → E) (hs : Submodule.span ℝ (Set.range a) = ⊤) (c : J → ℝ) (hc : ∑ j, c j • a j = 0) (h1 : ∀ b : J → ℝ, ∑ j, b j • a j = 0 → ∃ t : ℝ, b = t • c)

include hs hc h1

theorem values (y : J → ℝ) (hy : ∑ j, c j * y j = 0) : ∃ f : Dual ℝ E, ∀ j, f (a j) = y j := by
  refine factor a hs y fun b hb => ?_
  obtain ⟨t, rfl⟩ := h1 b hb
  have : ∑ j, (t • c) j • y j = t * ∑ j, c j * y j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [this, hy, mul_zero]

omit hs h1 in
theorem rel (f : Dual ℝ E) : ∑ j, c j * f (a j) = 0 := by
  have := congrArg f hc
  rw [map_sum, map_zero] at this
  rw [← this]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]

/-- one coefficient is zero -/
theorem zero_iff (j : J) : c j = 0 ↔ HF a {j}ᶜ := by
  classical
  constructor
  · intro h
    obtain ⟨f, hf⟩ := values a hs c hc h1 (Pi.single j 1) (Finset.sum_eq_zero fun i _ => by
      by_cases hi : i = j
      · rw [hi, h, zero_mul]
      · rw [Pi.single_eq_of_ne hi, mul_zero])
    refine ⟨f, fun i => ?_, ?_⟩
    · rw [hf]; by_cases hi : i = j
      · rw [hi, Pi.single_eq_same]; exact zero_le_one
      · rw [Pi.single_eq_of_ne hi]
    · ext i
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, hf]
      by_cases hi : i = j
      · simp [hi]
      · simp [hi]
  · rintro ⟨f, hf, hZ⟩
    have m : ∀ i, i ≠ j ↔ f (a i) = 0 := fun i => by
      have : i ∈ ({j}ᶜ : Set J) ↔ i ∈ {j | f (a j) = 0} := by rw [hZ]
      simpa using this
    have r := rel a c hc f
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [(m i).1 hi, mul_zero]) (fun h => absurd (Finset.mem_univ j) h)] at r
    exact (mul_eq_zero.1 r).resolve_right fun h => (m j).2 h rfl

/-- two coefficients have opposite signs -/
theorem opp_iff (j k : J) (hjk : j ≠ k) (hj : c j ≠ 0) (hk : c k ≠ 0) : c j * c k < 0 ↔ HF a {j, k}ᶜ := by
  classical
  constructor
  · intro h
    let y : J → ℝ := fun i => if i = j then |c k| else if i = k then |c j| else 0
    have yj : y j = |c k| := by simp [y]
    have yk : y k = |c j| := by simp [y, hjk.symm]
    have y0 : ∀ i, i ≠ j → i ≠ k → y i = 0 := fun i h1 h2 => by simp [y, h1, h2]
    have ys : ∑ i, c i * y i = 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({j, k} : Finset J)) fun i _ hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [y0 i hi.1 hi.2, mul_zero], Finset.sum_pair hjk, yj, yk]
      rcases mul_neg_iff.1 h with ⟨p, q⟩ | ⟨p, q⟩
      · rw [abs_of_pos p, abs_of_neg q]; ring
      · rw [abs_of_neg p, abs_of_pos q]; ring
    obtain ⟨f, hf⟩ := values a hs c hc h1 y ys
    refine ⟨f, fun i => ?_, ?_⟩
    · rw [hf]; simp only [y]; split_ifs <;> positivity
    · ext i
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, hf, not_or]
      constructor
      · rintro ⟨h1, h2⟩; exact y0 i h1 h2
      · intro h0
        refine ⟨?_, ?_⟩
        · rintro rfl; rw [yj] at h0; exact hk (abs_eq_zero.1 h0)
        · rintro rfl; rw [yk] at h0; exact hj (abs_eq_zero.1 h0)
  · rintro ⟨f, hf, hZ⟩
    have m : ∀ i, (i ≠ j ∧ i ≠ k) ↔ f (a i) = 0 := fun i => by
      have : i ∈ ({j, k}ᶜ : Set J) ↔ i ∈ {j | f (a j) = 0} := by rw [hZ]
      simpa using this
    have r := rel a c hc f
    rw [← Finset.sum_subset (Finset.subset_univ ({j, k} : Finset J)) fun i _ hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [(m i).1 hi, mul_zero], Finset.sum_pair hjk] at r
    have pj : 0 < f (a j) := lt_of_le_of_ne (hf j) fun h => ((m j).2 h.symm).1 rfl
    have pk : 0 < f (a k) := lt_of_le_of_ne (hf k) fun h => ((m k).2 h.symm).2 rfl
    have e : c j * c k * f (a j) = - (c k ^ 2 * f (a k)) := by linear_combination c k * r
    have : c j * c k * f (a j) < 0 := by rw [e]; have := sq_pos_of_ne_zero hk; have := mul_pos this pk; linarith
    exact neg_of_mul_neg_left this pj.le

end one

/-- the relations of a spanning family with at most one element more than the dimension -/
theorem one_rel [FiniteDimensional ℝ E] (a : J → E) (hs : Submodule.span ℝ (Set.range a) = ⊤) (hJ : Fintype.card J ≤ finrank ℝ E + 1) (c : J → ℝ) (hc : ∑ j, c j • a j = 0) (h0 : c ≠ 0)
    (b : J → ℝ) (hb : ∑ j, b j • a j = 0) : ∃ t : ℝ, b = t • c := by
  let L : (J → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ a
  have hr : LinearMap.range L = ⊤ := by rw [Fintype.range_linearCombination]; exact hs
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  rw [hr, finrank_top, finrank_fintype_fun_eq_card] at h1
  have h2 : finrank ℝ (LinearMap.ker L) ≤ 1 := by omega
  obtain ⟨w, hw⟩ := finrank_le_one_iff.1 h2
  obtain ⟨p, hp⟩ := hw ⟨c, by rw [LinearMap.mem_ker, Fintype.linearCombination_apply]; exact hc⟩
  obtain ⟨q, hq⟩ := hw ⟨b, by rw [LinearMap.mem_ker, Fintype.linearCombination_apply]; exact hb⟩
  have hp : p • w.1 = c := congrArg Subtype.val hp
  have hq : q • w.1 = b := congrArg Subtype.val hq
  have p0 : p ≠ 0 := by rintro rfl; exact h0 (by rw [← hp, zero_smul])
  exact ⟨q / p, by rw [← hp, ← hq, smul_smul, div_mul_cancel₀ _ p0]⟩

/-- **The core.** Two spanning families with at most one element more than the dimension and with the same zero sets of valid forms: a linear bijection carries the one to positive multiples of the other. -/
theorem core [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] (a : J → E) (a' : J → W) (hs : Submodule.span ℝ (Set.range a) = ⊤) (hs' : Submodule.span ℝ (Set.range a') = ⊤)
    (hd : finrank ℝ E = finrank ℝ W) (hJ : Fintype.card J ≤ finrank ℝ E + 1) (hZ : ∀ Z, HF a Z ↔ HF a' Z) :
    ∃ (g : E ≃ₗ[ℝ] W) (k : J → ℝ), ∀ j, 0 < k j ∧ g (a j) = k j • a' j := by
  classical
  obtain ⟨k, hk, hrel⟩ : ∃ k : J → ℝ, (∀ j, 0 < k j) ∧ ∀ b : J → ℝ, ∑ j, b j • a j = 0 → ∑ j, b j • (k j • a' j) = 0 := by
    by_cases hR : ∃ c : J → ℝ, c ≠ 0 ∧ ∑ j, c j • a j = 0
    swap
    · refine ⟨fun _ => 1, fun _ => one_pos, fun b hb => ?_⟩
      have : b = 0 := by by_contra h; exact hR ⟨b, h, hb⟩
      rw [this]; simp
    obtain ⟨c, c0, hc⟩ := hR
    have h1 := one_rel a hs hJ c hc c0
    -- a relation of the second family
    obtain ⟨c', c0', hc'⟩ : ∃ c' : J → ℝ, c' ≠ 0 ∧ ∑ j, c' j • a' j = 0 := by
      let L : (J → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ a
      let L' : (J → ℝ) →ₗ[ℝ] W := Fintype.linearCombination ℝ a'
      have hr : LinearMap.range L = ⊤ := by rw [Fintype.range_linearCombination]; exact hs
      have h2 := LinearMap.finrank_range_add_finrank_ker L
      rw [hr, finrank_top, finrank_fintype_fun_eq_card] at h2
      have h3 : finrank ℝ (LinearMap.ker L) ≠ 0 := by
        rw [Ne, Submodule.finrank_eq_zero]
        intro h
        have : c ∈ LinearMap.ker L := by rw [LinearMap.mem_ker, Fintype.linearCombination_apply]; exact hc
        rw [h] at this; exact c0 ((Submodule.mem_bot ℝ).1 this)
      have h4 : LinearMap.ker L' ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by rw [finrank_fintype_fun_eq_card]; omega)
      obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff _).1 h4
      exact ⟨x, x0, by rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hx; exact hx⟩
    have h1' := one_rel a' hs' (by omega) c' hc' c0'
    have z : ∀ j, c j = 0 ↔ c' j = 0 := fun j => by rw [zero_iff a hs c hc h1, zero_iff a' hs' c' hc' h1', hZ]
    have o : ∀ i j, i ≠ j → c i ≠ 0 → c j ≠ 0 → (c i * c j < 0 ↔ c' i * c' j < 0) := fun i j h hi hj => by
      rw [opp_iff a hs c hc h1 i j h hi hj, opp_iff a' hs' c' hc' h1' i j h (fun e => hi ((z i).2 e)) (fun e => hj ((z j).2 e)), hZ]
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by by_contra h; push Not at h; exact c0 (funext h)
    have hi' : c' i ≠ 0 := fun e => hi ((z i).2 e)
    refine ⟨fun j => if c j = 0 then 1 else (c' j / c j) * (c i / c' i), fun j => ?_, fun b hb => ?_⟩
    · show 0 < if c j = 0 then 1 else (c' j / c j) * (c i / c' i)
      split_ifs with h
      · exact one_pos
      · have h' : c' j ≠ 0 := fun e => h ((z j).2 e)
        by_cases hij : i = j
        · subst hij
          have : c' i / c i * (c i / c' i) = 1 := by field_simp
          rw [this]; exact one_pos
        · have key : 0 < (c i * c j) * (c' i * c' j) := by
            rcases lt_or_gt_of_ne (mul_ne_zero hi h) with q | q
            · exact mul_pos_of_neg_of_neg q ((o i j hij hi h).1 q)
            · refine mul_pos q (lt_of_le_of_ne (not_lt.1 fun r => ?_) (mul_ne_zero hi' h').symm)
              exact absurd ((o i j hij hi h).2 r) (not_lt.2 q.le)
          have e : c' j / c j * (c i / c' i) = (c i * c j) * (c' i * c' j) / ((c j) ^ 2 * (c' i) ^ 2) := by field_simp
          rw [e]; exact div_pos key (mul_pos (sq_pos_of_ne_zero h) (sq_pos_of_ne_zero hi'))
    · obtain ⟨t, rfl⟩ := h1 b hb
      have e : ∀ j, (t • c) j • ((if c j = 0 then 1 else (c' j / c j) * (c i / c' i)) • a' j) = (t * (c i / c' i)) • (c' j • a' j) := fun j => by
        rw [smul_smul, smul_smul, Pi.smul_apply, smul_eq_mul]
        congr 1
        split_ifs with h
        · rw [h, (z j).1 h]; ring
        · field_simp
      rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.smul_sum, hc', smul_zero]
  obtain ⟨g, hg⟩ := factor a hs (fun j => k j • a' j) hrel
  have hsur : LinearMap.range g = ⊤ := by
    rw [eq_top_iff, ← hs', Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨(k j)⁻¹ • a j, by rw [map_smul, hg, smul_smul, inv_mul_cancel₀ (hk j).ne', one_smul]⟩
  have hinj : Function.Injective g := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2 (LinearMap.range_eq_top.1 hsur)
  exact ⟨LinearEquiv.ofBijective g ⟨hinj, LinearMap.range_eq_top.1 hsur⟩, k, fun j => ⟨hk j, hg j⟩⟩

end core

section labels

variable {ι κ : Type} {d : ℕ}

theorem face_comp (w : κ → Fin d → ℝ) (σ : ι ≃ κ) (Z : Set ι) : IsFace (w ∘ σ) Z ↔ IsFace w (σ '' Z) := by
  constructor
  · rintro ⟨b, a, h1, h2⟩
    refine ⟨b, a, fun i => by have := h1 (σ.symm i); simpa using this, ?_⟩
    rw [h2]; ext i
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro h; exact ⟨σ.symm i, by simpa using h, by simp⟩
  · rintro ⟨b, a, h1, h2⟩
    refine ⟨b, a, fun i => h1 (σ i), ?_⟩
    ext i
    have : σ i ∈ σ '' Z ↔ i ∈ Z := σ.injective.mem_set_image
    rw [← this, h2]; rfl

theorem poly_comp (w : κ → Fin d → ℝ) (σ : ι ≃ κ) (h : IsPolytope w) : IsPolytope (w ∘ σ) :=
  ⟨by rw [σ.surjective.range_comp]; exact h.1, h.2.comp_embedding σ.toEmbedding⟩

/-- it is enough to look at realizations with the same names -/
theorem pu_of_refl (v : ι → Fin d → ℝ) (h : ∀ w : ι → Fin d → ℝ, IsPolytope w → IsCombIso v w (Equiv.refl ι) → IsProjIso v w (Equiv.refl ι)) : ProjectivelyUnique v := by
  intro κ _ w hw σ hσ
  exact h (w ∘ σ) (poly_comp w σ hw) fun Z => by rw [Equiv.coe_refl, Set.image_id, face_comp]; exact hσ Z

/-- the facets are read off the labelled face lattice -/
theorem fct_same [Fintype ι] {v w : ι → Fin d → ℝ} (hv : IsPolytope v) (hw : IsPolytope w) (hc : IsCombIso v w (Equiv.refl ι)) (Z : Set ι) :
    (IsFace v Z ∧ finrank ℝ (Submodule.span ℝ (hom v '' Z)) = d) ↔ (IsFace w Z ∧ finrank ℝ (Submodule.span ℝ (hom w '' Z)) = d) := by
  rw [← isFacet_iff v hv, ← isFacet_iff w hw]
  have h : ∀ Z, IsFace v Z ↔ IsFace w Z := fun Z => by have := hc Z; rwa [Equiv.coe_refl, Set.image_id] at this
  unfold IsFacet
  simp only [h]

end labels

section few

variable {ι : Type} [Fintype ι] {d : ℕ}

/-- **A d-polytope with at most d + 2 vertices is projectively unique.** -/
theorem few_vertices (v : ι → Fin d → ℝ) (hv : IsPolytope v) (h : Fintype.card ι ≤ d + 2) : ProjectivelyUnique v := by
  refine pu_of_refl v fun w hw hc => ?_
  obtain ⟨g, k, hg⟩ := core (hom v) (hom w) (span_of_affine v hv.1) (span_of_affine w hw.1) rfl (by rw [finrank_Eh]; omega) fun Z => by
    have := hc Z
    rw [Equiv.coe_refl, Set.image_id] at this
    exact (face_iff v Z).symm.trans (this.trans (face_iff w Z))
  exact ⟨g, k, hg⟩

/-! ## 4. At most d + 2 facets -/
/-- a vector that satisfies the inequalities of the facets is a combination of the vertices with coefficients >= 0 -/
theorem cone_comb (v : ι → Fin d → ℝ) (hs : Submodule.span ℝ (Set.range (hom v)) = ⊤) (h : Fct v → Dual ℝ (Eh d)) (H : Forms v h) (x : Eh d) (hx : ∀ F, 0 ≤ h F x) :
    ∃ m : ι → ℝ, (∀ i, 0 ≤ m i) ∧ x = ∑ i, m i • hom v i := by
  classical
  have hg := PT4.Sm2.facet_gen v hs h H.nn H.zr x hx
  have ht : 0 ≤ x.1 := hg (LinearMap.fst ℝ ℝ (Fin d → ℝ)) fun i => zero_le_one
  rcases ht.lt_or_eq with ht | ht
  · have hy : x.1⁻¹ • x.2 ∈ convexHull ℝ (Set.range v) := mem_hull v _ fun g hg' => by
      have e : ((1, x.1⁻¹ • x.2) : Eh d) = x.1⁻¹ • x := Prod.ext (by simp [ht.ne']) rfl
      rw [e, map_smul, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 ht.le) (hg g hg')
    rw [convexHull_range_eq_exists_affineCombination] at hy
    obtain ⟨s, m, hm0, hm1, hm2⟩ := hy
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hm1] at hm2
    refine ⟨fun i => if i ∈ s then x.1 * m i else 0, fun i => ?_, ?_⟩
    · show 0 ≤ if i ∈ s then x.1 * m i else 0
      split_ifs with hi
      · exact mul_nonneg ht.le (hm0 i hi)
      · exact le_rfl
    · have e1 : ∑ i, (if i ∈ s then x.1 * m i else 0) • hom v i = ∑ i ∈ s, (x.1 * m i) • hom v i := by
        rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by simp [hi]]
        exact Finset.sum_congr rfl fun i hi => by simp [hi]
      rw [e1]
      apply Prod.ext
      · rw [Prod.fst_sum]
        simp only [Prod.smul_mk, smul_eq_mul, mul_one]
        rw [← Finset.mul_sum, hm1, mul_one]
      · rw [Prod.snd_sum]
        simp only [Prod.smul_mk, mul_smul]
        rw [← Finset.smul_sum, hm2, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  · refine ⟨0, fun i => le_rfl, ?_⟩
    have hz : ∀ g : Dual ℝ (Eh d), 0 ≤ g x := fun g => by
      obtain ⟨e, he, h3⟩ := PT4.Sm2.small (fun _ : ι => (1 : ℝ)) (fun i => g (hom v i)) fun i => ⟨zero_le_one, fun h => absurd h one_ne_zero⟩
      have := hg (LinearMap.fst ℝ ℝ (Fin d → ℝ) + e • g) fun i => h3 i
      rw [LinearMap.add_apply, LinearMap.fst_apply, ← ht, zero_add, LinearMap.smul_apply, smul_eq_mul] at this
      exact nonneg_of_mul_nonneg_right this he
    have : x = 0 := (Module.forall_dual_apply_eq_zero_iff ℝ x).1 fun g => le_antisymm (by have := hz (-g); rw [LinearMap.neg_apply] at this; linarith) (hz g)
    rw [this]; simp

/-- forms with given zero sets that cut out the cone over the vertices -/
structure Cut {Φ : Type} (v : ι → Fin d → ℝ) (S : Φ → Set ι) (q : Φ → Dual ℝ (Eh d)) : Prop where
  nn : ∀ F i, 0 ≤ q F (hom v i)
  zr : ∀ F i, q F (hom v i) = 0 ↔ i ∈ S F
  gen : ∀ x, (∀ F, 0 ≤ q F x) → ∃ m : ι → ℝ, (∀ i, 0 ≤ m i) ∧ x = ∑ i, m i • hom v i

theorem Cut.zs {Φ : Type} [Fintype Φ] {v : ι → Fin d → ℝ} {S : Φ → Set ι} {q : Φ → Dual ℝ (Eh d)} (H : Cut v S q) (Z : Set Φ) : HF q Z ↔ ∃ A : Set ι, Z = {F | A ⊆ S F} := by
  classical
  constructor
  · rintro ⟨φ, h1, h2⟩
    obtain ⟨x, rfl⟩ := (Module.evalEquiv ℝ (Eh d)).surjective φ
    have ev : ∀ F, Module.evalEquiv ℝ (Eh d) x (q F) = q F x := fun F => rfl
    simp only [ev] at h1 h2
    obtain ⟨m, hm, hx⟩ := H.gen x h1
    refine ⟨{i | m i ≠ 0}, ?_⟩
    rw [h2]; ext F
    simp only [Set.mem_ofPred_eq]
    rw [hx, map_sum, Finset.sum_eq_zero_iff_of_nonneg fun i _ => by rw [map_smul, smul_eq_mul]; exact mul_nonneg (hm i) (H.nn F i)]
    constructor
    · intro h i hi
      have := h i (Finset.mem_univ i)
      rw [map_smul, smul_eq_mul] at this
      exact (H.zr F i).1 ((mul_eq_zero.1 this).resolve_left hi)
    · intro h i _
      rw [map_smul, smul_eq_mul]
      by_cases hi : m i = 0
      · rw [hi, zero_mul]
      · rw [(H.zr F i).2 (h hi), mul_zero]
  · rintro ⟨A, rfl⟩
    let x : Eh d := ∑ i ∈ Finset.univ.filter (fun i => i ∈ A), hom v i
    have e : ∀ F, Module.evalEquiv ℝ (Eh d) x (q F) = ∑ i ∈ Finset.univ.filter (fun i => i ∈ A), q F (hom v i) := fun F => map_sum (q F) _ _
    refine ⟨Module.evalEquiv ℝ (Eh d) x, fun F => by rw [e]; exact Finset.sum_nonneg fun i _ => H.nn F i, ?_⟩
    ext F
    simp only [Set.mem_ofPred_eq]
    rw [e, Finset.sum_eq_zero_iff_of_nonneg fun i _ => H.nn F i]
    exact ⟨fun h i hi => (H.zr F i).2 (h (Finset.mem_filter.1 hi).2), fun h i hi => (H.zr F i).1 (h i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩))⟩

theorem Cut.span {Φ : Type} [Fintype Φ] {v : ι → Fin d → ℝ} {S : Φ → Set ι} {q : Φ → Dual ℝ (Eh d)} (H : Cut v S q) : Submodule.span ℝ (Set.range q) = ⊤ := by
  by_contra hne
  obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  obtain ⟨x, rfl⟩ := (Module.evalEquiv ℝ (Eh d)).surjective φ
  have hz : ∀ F, q F x = 0 := fun F => hφ (Submodule.subset_span ⟨F, rfl⟩)
  obtain ⟨m, hm, hx⟩ := H.gen x fun F => (hz F).ge
  obtain ⟨m', hm', hx'⟩ := H.gen (-x) fun F => by rw [map_neg, hz, neg_zero]
  have e1 : x.1 = ∑ i, m i := by rw [hx, Prod.fst_sum]; simp
  have e2 : -x.1 = ∑ i, m' i := by
    have : (-x).1 = ∑ i, m' i := by rw [hx', Prod.fst_sum]; simp
    exact this
  have p1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hm i
  have p2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hm' i
  have e3 : ∑ i, m i = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => hm i] at e3
  apply hφ0
  have : x = 0 := by rw [hx]; exact Finset.sum_eq_zero fun i hi => by rw [e3 i hi, zero_smul]
  rw [this, map_zero]

noncomputable local instance (v : ι → Fin d → ℝ) : Fintype (Fct v) := Fintype.ofFinite _

/-- **A d-polytope with at most d + 2 facets is projectively unique.** -/
theorem few_facets (v : ι → Fin d → ℝ) (hv : IsPolytope v) (h : Nat.card (Fct v) ≤ d + 2) : ProjectivelyUnique v := by
  classical
  refine pu_of_refl v fun w hw hc => ?_
  have hs := span_of_affine v hv.1
  have hs' := span_of_affine w hw.1
  obtain ⟨p, P⟩ := exists_forms v
  obtain ⟨r, R⟩ := exists_forms w
  let q : Fct v → Dual ℝ (Eh d) := fun F => r ⟨F.1, (fct_same hv hw hc F.1).1 F.2⟩
  have C1 : Cut v (fun F : Fct v => F.1) p := ⟨P.nn, P.zr, cone_comb v hs p P⟩
  have C2 : Cut w (fun F : Fct v => F.1) q := ⟨fun F i => R.nn _ i, fun F i => R.zr _ i, fun x hx => cone_comb w hs' r R x fun G => hx ⟨G.1, (fct_same hv hw hc G.1).2 G.2⟩⟩
  obtain ⟨g, k, hg⟩ := core p q C1.span C2.span rfl (by rw [Subspace.dual_finrank_eq, finrank_Eh, ← Nat.card_eq_fintype_card]; omega) fun Z => (C1.zs Z).trans (C2.zs Z).symm
  let G : Eh d ≃ₗ[ℝ] Eh d := ((Module.evalEquiv ℝ (Eh d)).trans g.symm.dualMap).trans (Module.evalEquiv ℝ (Eh d)).symm
  have hG : ∀ (f : Dual ℝ (Eh d)) x, f (G x) = g.symm f x := fun f x => by
    have : Module.evalEquiv ℝ (Eh d) (G x) = g.symm.dualMap (Module.evalEquiv ℝ (Eh d) x) := LinearEquiv.apply_symm_apply _ _
    exact LinearMap.congr_fun this f
  have hq : ∀ F, g.symm (q F) = (k F)⁻¹ • p F := fun F => by
    rw [LinearEquiv.symm_apply_eq, map_smul, (hg F).2, smul_smul, inv_mul_cancel₀ (hg F).1.ne', one_smul]
  have hz : ∀ i F, q F (G (hom v i)) = (k F)⁻¹ * p F (hom v i) := fun i F => by rw [hG, hq, LinearMap.smul_apply, smul_eq_mul]
  have hr : ∀ i (F : Fct w), r F (G (hom v i)) = q ⟨F.1, (fct_same hv hw hc F.1).2 F.2⟩ (G (hom v i)) := fun i F => rfl
  refine ⟨G, fun i => (G (hom v i)).1, fun i => ?_⟩
  have h1 : G (hom v i) ∈ Submodule.span ℝ (hom w '' {i}) := PT4.Sm2.face_span w hs' r R.nn R.zr {i} (face_vertex w hw.2 i) _ fun F hF => by
    rw [hr, hz, (P.zr _ i).2 (hF rfl), mul_zero]
  rw [Set.image_singleton, Submodule.mem_span_singleton] at h1
  obtain ⟨c, hc'⟩ := h1
  have e : (G (hom v i)).1 = c := by rw [← hc']; simp
  have h2 : 0 ≤ c := by
    rw [← e]
    exact PT4.Sm2.facet_gen w hs' r R.nn R.zr (G (hom v i)) (fun F => by rw [hr, hz]; exact mul_nonneg (inv_nonneg.2 (hg _).1.le) (P.nn _ i)) (LinearMap.fst ℝ ℝ (Fin d → ℝ)) fun i => zero_le_one
  have h3 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc'
    exact hom_ne v i (G.injective (by rw [← hc', map_zero]))
  simp only [e]
  exact ⟨lt_of_le_of_ne h2 h3.symm, hc'.symm⟩

end few

end PT4.Dim3
