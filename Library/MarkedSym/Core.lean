/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Restrict.Slack

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
An automorphism of the face poset that keeps a face K and fixes each vertex of a facet of K fixes each vertex of K.

The proof here is another one: it needs no flags and no chain of facets.

x : V -> E is a finite family of vectors, E a real space of finite dimension. A face is the zero set Z of a linear form that is 0 on x_i, i in Z, and > 0 on the other x_i (`Vf`); rk Z is the dimension of the span of x_i, i in Z. `Cov x H K`: H is a face, H is in K, H /= K, rk H + 1 = rk K ("H is a facet of K").
(a) `two`: let R be a face with rk R = rk K - 2. At most two facets of K contain R. Let F, H, J be three of them. They meet two by two in R. Take a in F, b in H, m in J, all not in R. Then x_m = s x_b + t x_a + (a vector of span R). The form of F gives s > 0, the form of H gives t > 0. The form of J is 0 at x_m and > 0 at x_a and x_b: contradiction.
(b) `conn`: let S be a nonempty set of facets of K such that F in S, and H a facet of K that meets F in a facet of F, give H in S. Then S holds all facets of K. Let f_F be the forms, and C the set of all y in span K where f_F(y) >= 0 for all F in S. Step a: y in C with f_F(y) = 0 for one F in S satisfies each inequality that is valid on K: y is in span F, each facet R of F is F meet H with a facet H of K [there is a second way up], H is in S, so f_H(y) >= 0, and f_H is a positive multiple of the form of R on span F; so y satisfies all facet inequalities of F, and these give all valid ones. Step b: there are F, H in S and a direction w in span K with f_F(w) > 0 and f_H(w) < 0. For y in C the line y + t w leaves C in both directions, at points y + t w and y - t' w of step a. y is between them, so y satisfies each valid inequality. Step c: if J is a facet of K not in S, p the sum of the x_i, i in J, and m in K not in J, then p - e x_m is in C for a small e > 0, and f_J(p - e x_m) < 0: contradiction.
(c) `fix_face`, induction on rk K: let s be an automorphism with s K = K that fixes each vertex of a facet of K. S = the facets of K that s fixes vertex by vertex. Let F be in S, H a facet of K, F meet H a facet of F. s H is a facet of K [automorphisms keep the rank: a face of rank r > 0 has a facet] and contains F meet H. By (a) s H = F or s H = H. s H = F = s F is false. So s H = H, and s fixes each vertex of the facet F meet H of H. By induction s fixes each vertex of H. So H is in S. By (b) S holds all facets of K; each vertex of K is in one of them, or is K.

`Aut x s` says: Z is a face iff s Z is a face, for each set Z. It assumes no isometry and no projective map. The hypotheses "the empty set is a face" and "each vertex is a face" are true for a polytope.

=== STATEMENTS
* Cov, coatom, gen_rel, two, conn, Aut, rk_eq, fix_face : Words of this file. x : V -> E is a family of vectors in a real space E of finite dimension; V is finite where the theorem asks for it. A face (`Vf x Z`) is the set Z of the names where a linear form that is >= 0 on all x_i is 0. rk Z is the dimension of the span of the x_i, i in Z. `Cov x H K` (H is a facet of the face K): H is a face, H is in K, H /= K, and rk H + 1 = rk K. For a d-polytope v one takes x_i = (1, v_i) in R x R^d; then these faces are the faces of v. `Aut x s`: a set Z is a face if and only if s Z is a face.
* eq_of_rk : a face of the same rank inside a face is the whole face
* dec : Coordinates along one step of rank 1
* rk_le : An automorphism keeps the rank of each face
-/

/-! # Marked sym: core

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Mk

open PT4.GConv (Vf rk vf_univ vf_of_nonneg zero_span rel_face rk_mono rk_lt face_rk_lt between cover diamond rk_empty)

variable {V E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {x : V → E}

/-- `H` is a facet of the face `K` -/
def Cov (x : V → E) (H K : Set V) : Prop := Vf x H ∧ H ⊂ K ∧ rk x H + 1 = rk x K

omit [FiniteDimensional ℝ E] in
theorem inter_face {A B : Set V} (hA : Vf x A) (hB : Vf x B) : Vf x (A ∩ B) := by
  obtain ⟨f, f0, f1⟩ := hA
  obtain ⟨g, g0, g1⟩ := hB
  have fn : ∀ i, 0 ≤ f (x i) := fun i => by by_cases h : i ∈ A; exacts [(f0 i h).ge, (f1 i h).le]
  have gn : ∀ i, 0 ≤ g (x i) := fun i => by by_cases h : i ∈ B; exacts [(g0 i h).ge, (g1 i h).le]
  refine ⟨f + g, fun i hi => ?_, fun i hi => ?_⟩
  · rw [LinearMap.add_apply, f0 i hi.1, g0 i hi.2, add_zero]
  · rw [LinearMap.add_apply]
    by_cases h : i ∈ A
    · have := g1 i fun q => hi ⟨h, q⟩
      linarith [fn i]
    · have := f1 i h
      linarith [gn i]

/-- a face of the same rank inside a face is the whole face -/
theorem eq_of_rk {A B : Set V} (hA : Vf x A) (h : A ⊆ B) (hr : rk x B ≤ rk x A) : A = B := by
  by_contra q
  exact absurd (face_rk_lt hA (lt_of_le_of_ne h q)) (not_lt.2 hr)

/-- above a proper face G of K there is a facet of K -/
theorem coatom [Finite V] {K : Set V} (hK : Vf x K) : ∀ (n : ℕ) (G : Set V), (K \ G).ncard = n → Vf x G → G ⊂ K → ∃ H, G ⊆ H ∧ Cov x H K := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn hG h
  by_cases hr : rk x G + 2 ≤ rk x K
  · obtain ⟨H, hH, h1, h2⟩ := between hG hK h hr
    obtain ⟨H', a, b⟩ := ih (K \ H).ncard (by
      rw [← hn]
      obtain ⟨j, hj, hjG⟩ := Set.exists_of_ssubset h1
      exact Set.ncard_lt_ncard ⟨fun i hi => ⟨hi.1, fun q => hi.2 (h1.1 q)⟩, fun q => (q ⟨h2.1 hj, hjG⟩).2 hj⟩ (Set.toFinite _)) H rfl hH h2
    exact ⟨H', h1.1.trans a, b⟩
  · have := face_rk_lt hG h
    exact ⟨G, le_rfl, hG, h, by omega⟩

/-- coordinates along one step of rank 1 -/
theorem dec {R F : Set V} (hRF : R ⊆ F) (hr : rk x F ≤ rk x R + 1) {ψ : Dual ℝ E} (ψ0 : ∀ i ∈ R, ψ (x i) = 0) {j : V} (hj : j ∈ F) (hψ : ψ (x j) ≠ 0) :
    ∀ y ∈ Submodule.span ℝ (x '' F), ∃ a : ℝ, ∃ u ∈ Submodule.span ℝ (x '' R), y = a • x j + u := by
  intro y hy
  let W := Submodule.span ℝ {x j} ⊔ Submodule.span ℝ (x '' R)
  have w1 : W ≤ Submodule.span ℝ (x '' F) :=
    sup_le (Submodule.span_le.2 (by rintro _ rfl; exact Submodule.subset_span ⟨j, hj, rfl⟩)) (Submodule.span_mono (Set.image_mono hRF))
  have w2 : Submodule.span ℝ (x '' R) < W := by
    refine lt_of_le_of_ne le_sup_right fun q => hψ (zero_span ψ0 _ ?_)
    rw [q]; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have w3 := Submodule.finrank_lt_finrank_of_lt w2
  have w4 : W = Submodule.span ℝ (x '' F) := Submodule.eq_of_le_of_finrank_le w1 (by unfold rk at hr; omega)
  rw [← w4] at hy
  obtain ⟨z, hz, u, hu, e⟩ := Submodule.mem_sup.1 hy
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨a, u, hu, e.symm⟩

/-- a vector in the span of `K` that satisfies the facet inequalities of `K` satisfies every inequality that is valid on `K` -/
theorem gen_rel [Finite V] {K : Set V} {y : E} (hy : y ∈ Submodule.span ℝ (x '' K))
    (h : ∀ f : Dual ℝ E, (∀ i ∈ K, 0 ≤ f (x i)) → rk x {i | i ∈ K ∧ f (x i) = 0} + 1 = rk x K → 0 ≤ f y) :
    ∀ g : Dual ℝ E, (∀ i ∈ K, 0 ≤ g (x i)) → 0 ≤ g y := by
  classical
  have := Fintype.ofFinite K
  let L := Submodule.span ℝ (x '' K)
  let x' : K → L := fun i => ⟨x i, Submodule.subset_span ⟨i, i.2, rfl⟩⟩
  have im : ∀ Z : Set K, (Submodule.span ℝ (x' '' Z)).map L.subtype = Submodule.span ℝ (x '' (Subtype.val '' Z)) := fun Z => by
    rw [Submodule.map_span, Set.image_image, Set.image_image]; rfl
  have fr : ∀ Z : Set K, finrank ℝ (Submodule.span ℝ (x' '' Z)) = rk x (Subtype.val '' Z) := fun Z => by
    unfold rk
    rw [← im Z]
    exact (Submodule.equivMapOfInjective L.subtype L.injective_subtype _).finrank_eq
  have hs : Submodule.span ℝ (Set.range x') = ⊤ := by
    apply Submodule.map_injective_of_injective L.injective_subtype
    rw [← Set.image_univ, im, Set.image_univ, Subtype.range_val, Submodule.map_top, Submodule.range_subtype]
  intro g hg
  refine PT4Fin.gen x' hs ⟨y, hy⟩ (fun f hf hr => ?_) (g ∘ₗ L.subtype) fun i => hg i i.2
  obtain ⟨f', hf'⟩ := f.exists_extend
  have e : ∀ z : L, f' z = f z := fun z => by rw [← hf']; rfl
  have := h f' (fun i hi => by have := hf ⟨i, hi⟩; rwa [← e] at this) (by
    rw [fr] at hr
    have e1 : (Subtype.val '' {i : K | f (x' i) = 0}) = {i | i ∈ K ∧ f' (x i) = 0} := by
      ext i
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨j.2, (e (x' j)).trans hj⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨i, h1⟩, (e (x' ⟨i, h1⟩)).symm.trans h2, rfl⟩
    rw [e1] at hr
    rw [hr]; rfl)
  rwa [← e]

/-- AT MOST TWO: a face `R` with rank two less than `K` lies in at most two facets of `K` -/
theorem two {K R F H J : Set V} (hF : Cov x F K) (hH : Cov x H K) (hJ : Cov x J K) (hR : Vf x R) (rF : R ⊆ F) (rH : R ⊆ H) (rJ : R ⊆ J)
    (hr : rk x R + 2 = rk x K) (hFH : F ≠ H) : J = F ∨ J = H := by
  by_contra hc
  push Not at hc
  have meet : ∀ {A B : Set V}, Cov x A K → Cov x B K → R ⊆ A → R ⊆ B → A ≠ B → A ∩ B = R := fun {A B} hA hB a b ne => by
    have h1 := inter_face hA.1 hB.1
    have h2 : A ∩ B ⊂ A := lt_of_le_of_ne Set.inter_subset_left fun q => ne (eq_of_rk hA.1 (by rw [← q]; exact Set.inter_subset_right) (by have := hA.2.2; have := hB.2.2; omega))
    have h3 := face_rk_lt h1 h2
    exact (eq_of_rk hR (Set.subset_inter a b) (by have := hA.2.2; omega)).symm
  have ex : ∀ {A : Set V}, Cov x A K → R ⊆ A → ∃ i ∈ A, i ∉ R := fun {A} hA a => by
    apply Set.exists_of_ssubset
    refine lt_of_le_of_ne a fun q => ?_
    have := hA.2.2
    rw [← q] at this
    omega
  obtain ⟨a, haF, haR⟩ := ex hF rF
  obtain ⟨b, hbH, hbR⟩ := ex hH rH
  obtain ⟨m, hmJ, hmR⟩ := ex hJ rJ
  obtain ⟨f, f0, f1⟩ := hF.1
  obtain ⟨h, h0, h1⟩ := hH.1
  obtain ⟨g, g0, g1⟩ := hJ.1
  have nb : b ∉ F := fun q => hbR (by rw [← meet hF hH rF rH hFH]; exact ⟨q, hbH⟩)
  have na : a ∉ H := fun q => haR (by rw [← meet hF hH rF rH hFH]; exact ⟨haF, q⟩)
  have ma : a ∉ J := fun q => haR (by rw [← meet hF hJ rF rJ (Ne.symm hc.1)]; exact ⟨haF, q⟩)
  have mb : b ∉ J := fun q => hbR (by rw [← meet hH hJ rH rJ (Ne.symm hc.2)]; exact ⟨hbH, q⟩)
  have mF : m ∉ F := fun q => hmR (by rw [← meet hF hJ rF rJ (Ne.symm hc.1)]; exact ⟨q, hmJ⟩)
  have mH : m ∉ H := fun q => hmR (by rw [← meet hH hJ rH rJ (Ne.symm hc.2)]; exact ⟨q, hmJ⟩)
  obtain ⟨s, u, hu, e1⟩ := dec hF.2.1.1 hF.2.2.ge f0 (hH.2.1.1 hbH) (f1 b nb).ne' (x m) (Submodule.subset_span ⟨m, hJ.2.1.1 hmJ, rfl⟩)
  obtain ⟨t, w, hw, e2⟩ := dec rF (by have := hF.2.2; omega) (fun i hi => h0 i (rH hi)) haF (h1 a na).ne' u hu
  have vf : f (x m) = s * f (x b) := by
    rw [e1, map_add, map_smul, zero_span f0 u hu, add_zero, smul_eq_mul]
  have vh : h (x m) = t * h (x a) := by
    rw [e1, e2, map_add, map_smul, map_add, map_smul, h0 b hbH, zero_span (fun i hi => h0 i (rH hi)) w hw]; simp
  have vg : g (x m) = s * g (x b) + t * g (x a) := by
    rw [e1, e2, map_add, map_smul, map_add, map_smul, zero_span (fun i hi => g0 i (rJ hi)) w hw]; simp
  have ps : 0 < s := pos_of_mul_pos_left (by rw [← vf]; exact f1 m mF) (f1 b nb).le
  have pt : 0 < t := pos_of_mul_pos_left (by rw [← vh]; exact h1 m mH) (h1 a na).le
  rw [g0 m hmJ] at vg
  have := mul_pos ps (g1 b mb)
  have := mul_pos pt (g1 a ma)
  linarith

/-- CONNECTED: a nonempty set of facets of `K` that contains, with `F`, each facet `H` that meets `F` in a facet of `F`, holds all facets of `K` -/
theorem conn [Finite V] (h0 : Vf x ∅) {K : Set V} (hK : Vf x K) (S : Set V → Prop) (hS : ∀ F, S F → Cov x F K) {F0 : Set V} (hF0 : S F0)
    (cl : ∀ F H, S F → Cov x H K → Cov x (F ∩ H) F → S H) : ∀ J, Cov x J K → S J := by
  classical
  intro J hJ
  by_contra hJS
  -- the forms
  have ex : ∀ F : Set V, ∃ f : Dual ℝ E, Vf x F → (∀ i ∈ F, f (x i) = 0) ∧ ∀ i, i ∉ F → 0 < f (x i) := fun F => by
    by_cases h : Vf x F
    · obtain ⟨f, a⟩ := h; exact ⟨f, fun _ => a⟩
    · exact ⟨0, fun q => absurd q h⟩
  choose φ hφ using ex
  have φ0 : ∀ {F}, Cov x F K → ∀ i ∈ F, φ F (x i) = 0 := fun h => (hφ _ h.1).1
  have φ1 : ∀ {F}, Cov x F K → ∀ i, i ∉ F → 0 < φ F (x i) := fun h => (hφ _ h.1).2
  have φn : ∀ {F}, Cov x F K → ∀ i, 0 ≤ φ F (x i) := fun {F} h i => by by_cases q : i ∈ F; exacts [(φ0 h i q).ge, (φ1 h i q).le]
  -- a neighbour through each facet of a facet
  have nb : ∀ F R, S F → Cov x R F → ∃ H, S H ∧ F ∩ H = R ∧ ∃ i ∈ H, i ∉ F := fun F R hF hR => by
    have hc := hS F hF
    obtain ⟨H, a, b, c, d, e⟩ := diamond hR.1 hc.1 hK hR.2.1.1 hc.2.1
    have hi : F ∩ H = R := Set.Subset.antisymm (fun i hi => d i hi.2 hi.1) (Set.subset_inter hR.2.1.1 b.1)
    obtain ⟨i, i1, i2⟩ := Set.exists_of_ssubset b
    refine ⟨H, cl F H hF ⟨a, ?_, by have := hR.2.2; have := hc.2.2; omega⟩ (by rw [hi]; exact hR), hi, i, i1, fun q => i2 (d i i1 q)⟩
    refine lt_of_le_of_ne c fun q => ?_
    have := hR.2.2; have := hc.2.2
    rw [q] at e; omega
  -- step a: in the hyperplane of a facet in S
  have sa : ∀ F, S F → ∀ y ∈ Submodule.span ℝ (x '' F), (∀ H, S H → 0 ≤ φ H y) → ∀ g : Dual ℝ E, (∀ i ∈ K, 0 ≤ g (x i)) → 0 ≤ g y := by
    intro F hF y hy hp g hg
    have hc := hS F hF
    refine gen_rel hy (fun f hf hr => ?_) g fun i hi => hg i (hc.2.1.1 hi)
    set R := {i | i ∈ F ∧ f (x i) = 0} with hR
    have cR : Cov x R F := ⟨rel_face hc.1 f hf, lt_of_le_of_ne (fun i hi => hi.1) (fun q => by rw [q] at hr; omega), hr⟩
    obtain ⟨H, sH, e, -⟩ := nb F R hF cR
    obtain ⟨j, hj, hjR⟩ := Set.exists_of_ssubset cR.2.1
    have hjH : j ∉ H := fun q => hjR (by rw [← e]; exact ⟨hj, q⟩)
    have z0 : ∀ i ∈ R, φ H (x i) = 0 := fun i hi => φ0 (hS H sH) i (by rw [← e] at hi; exact hi.2)
    obtain ⟨a, u, hu, ey⟩ := dec cR.2.1.1 hr.ge z0 hj (φ1 (hS H sH) j hjH).ne' y hy
    have h1 := hp H sH
    rw [ey, map_add, map_smul, zero_span z0 u hu, add_zero, smul_eq_mul] at h1
    have ha : 0 ≤ a := nonneg_of_mul_nonneg_left h1 (φ1 (hS H sH) j hjH)
    rw [ey, map_add, map_smul, zero_span (fun i (hi : i ∈ R) => hi.2) u hu, add_zero, smul_eq_mul]
    exact mul_nonneg ha (hf j hj)
  -- step b: along a line
  have sb : ∀ y ∈ Submodule.span ℝ (x '' K), (∀ H, S H → 0 ≤ φ H y) → ∀ w ∈ Submodule.span ℝ (x '' K), (∃ H, S H ∧ φ H w < 0) →
      ∃ t : ℝ, 0 ≤ t ∧ ∀ g : Dual ℝ E, (∀ i ∈ K, 0 ≤ g (x i)) → 0 ≤ g (y + t • w) := by
    intro y hy hp w hw ⟨H, sH, hH⟩
    obtain ⟨F, ⟨sF, hF⟩, hmin⟩ := Set.exists_min_image {F | S F ∧ φ F w < 0} (fun F => φ F y / (-φ F w)) (Set.toFinite _) ⟨H, sH, hH⟩
    set t := φ F y / (-φ F w) with ht
    have t0 : 0 ≤ t := div_nonneg (hp F sF) (by linarith)
    have tz : φ F (y + t • w) = 0 := by
      rw [map_add, map_smul, smul_eq_mul, ht]
      have : φ F w ≠ 0 := hF.ne
      field_simp; ring
    refine ⟨t, t0, sa F sF _ ?_ fun G sG => ?_⟩
    · have hc := hS F sF
      obtain ⟨j, hj, hjF⟩ := Set.exists_of_ssubset hc.2.1
      obtain ⟨a, u, hu, e⟩ := dec hc.2.1.1 hc.2.2.ge (φ0 hc) hj (φ1 hc j hjF).ne' (y + t • w) (Submodule.add_mem _ hy (Submodule.smul_mem _ _ hw))
      rw [e, map_add, map_smul, zero_span (φ0 hc) u hu, add_zero, smul_eq_mul] at tz
      have : a = 0 := (mul_eq_zero.1 tz).resolve_right (φ1 hc j hjF).ne'
      rw [e, this, zero_smul, zero_add]; exact hu
    · rw [map_add, map_smul, smul_eq_mul]
      rcases lt_or_ge (φ G w) 0 with q | q
      · have := hmin G ⟨sG, q⟩
        rw [le_div_iff₀ (by linarith)] at this
        linarith
      · have := mul_nonneg t0 q
        linarith [hp G sG]
  have hc0 := hS F0 hF0

  have ne0 : ∅ ⊂ F0 := by
    refine lt_of_le_of_ne (Set.empty_subset _) fun q => ?_
    have h1 := hc0.2.2
    rw [← q, rk_empty] at h1
    have : ∅ = J := eq_of_rk h0 (Set.empty_subset _) (by rw [rk_empty]; have := hJ.2.2; omega)
    rw [← this, q] at hJS
    exact hJS hF0
  obtain ⟨R, -, hR⟩ := coatom hc0.1 _ ∅ rfl h0 ne0
  obtain ⟨H, sH, eH, i, iH, iF⟩ := nb F0 R hF0 hR
  obtain ⟨j, jF, jR⟩ := Set.exists_of_ssubset hR.2.1
  have jH : j ∉ H := fun q => jR (by rw [← eH]; exact ⟨jF, q⟩)
  have mem : ∀ i ∈ K, x i ∈ Submodule.span ℝ (x '' K) := fun i hi => Submodule.subset_span ⟨i, hi, rfl⟩
  have iK := (hS H sH).2.1.1 iH
  have jK := hc0.2.1.1 jF
  have hw : x i - x j ∈ Submodule.span ℝ (x '' K) := Submodule.sub_mem _ (mem i iK) (mem j jK)
  have w1 : 0 < φ F0 (x i - x j) := by rw [map_sub, φ0 hc0 j jF, sub_zero]; exact φ1 hc0 i iF
  have w2 : φ H (x i - x j) < 0 := by rw [map_sub, φ0 (hS H sH) i iH, zero_sub]; linarith [φ1 (hS H sH) j jH]
  have sc : ∀ y ∈ Submodule.span ℝ (x '' K), (∀ H, S H → 0 ≤ φ H y) → ∀ g : Dual ℝ E, (∀ i ∈ K, 0 ≤ g (x i)) → 0 ≤ g y := by
    intro y hy hp g hg
    obtain ⟨t, t0, ht⟩ := sb y hy hp _ hw ⟨H, sH, w2⟩
    obtain ⟨s, s0, hs⟩ := sb y hy hp (-(x i - x j)) (Submodule.neg_mem _ hw) ⟨F0, hF0, by rw [map_neg]; linarith⟩
    have h1 := ht g hg
    have h2 := hs g hg
    rw [map_add, map_smul, smul_eq_mul] at h1 h2
    rw [map_neg] at h2
    rcases t0.eq_or_lt with q | q
    · rw [← q] at h1; linarith
    · have a1 := mul_nonneg s0 h1
      have a2 := mul_nonneg t0 h2
      have : 0 ≤ (s + t) * g y := by nlinarith
      exact nonneg_of_mul_nonneg_right this (by linarith)
  -- a point beyond J only
  have := Fintype.ofFinite V
  obtain ⟨m, mK, mJ⟩ := Set.exists_of_ssubset hJ.2.1
  let p : E := ∑ i ∈ J.toFinset, x i
  have pK : p ∈ Submodule.span ℝ (x '' K) := Submodule.sum_mem _ fun i hi => mem i (hJ.2.1.1 (Set.mem_toFinset.1 hi))
  have pF : ∀ F, S F → 0 < φ F p := fun F hF => by
    have hc := hS F hF
    obtain ⟨i, iJ, iF⟩ : ∃ i ∈ J, i ∉ F := by
      by_contra q
      push Not at q
      have : J = F := eq_of_rk hJ.1 q (by have := hc.2.2; have := hJ.2.2; omega)
      exact hJS (this ▸ hF)
    rw [map_sum]
    exact Finset.sum_pos' (fun i _ => φn hc i) ⟨i, Set.mem_toFinset.2 iJ, φ1 hc i iF⟩
  have pJ : φ J p = 0 := by rw [map_sum]; exact Finset.sum_eq_zero fun i hi => φ0 hJ i (Set.mem_toFinset.1 hi)
  obtain ⟨F1, sF1, hmin⟩ := Set.exists_min_image {F | S F} (fun F => φ F p / (φ F (x m) + 1)) (Set.toFinite _) ⟨F0, hF0⟩
  set ε := φ F1 p / (φ F1 (x m) + 1) with hε
  have ε0 : 0 < ε := div_pos (pF F1 sF1) (by linarith [φn (hS F1 sF1) m])
  have := sc (p - ε • x m) (Submodule.sub_mem _ pK (Submodule.smul_mem _ _ (mem m mK))) (fun F hF => by
    have h1 := hmin F hF
    have h2 := φn (hS F hF) m
    rw [le_div_iff₀ (by linarith)] at h1
    rw [map_sub, map_smul, smul_eq_mul]
    nlinarith) (φ J) fun i _ => φn hJ i
  rw [map_sub, map_smul, smul_eq_mul, pJ] at this
  have := mul_pos ε0 (φ1 hJ m mJ)
  linarith

/-! ## Automorphisms -/
/-- `s` carries faces to faces, in both directions -/
def Aut (x : V → E) (s : V ≃ V) : Prop := ∀ Z : Set V, Vf x Z ↔ Vf x (s '' Z)

omit [FiniteDimensional ℝ E] in
theorem Aut.symm {s : V ≃ V} (h : Aut x s) : Aut x s.symm := fun Z => by
  have := h (s.symm '' Z)
  rw [Equiv.image_symm_image] at this
  exact this.symm

/-- an automorphism keeps the rank of each face -/
theorem Aut.rk_le [Finite V] (h0 : Vf x ∅) {s : V ≃ V} (h : Aut x s) : ∀ (n : ℕ) (Z : Set V), rk x Z = n → Vf x Z → rk x Z ≤ rk x (s '' Z) := by
  intro n
  induction n with
  | zero => intro Z hn _; omega
  | succ n ih =>
    intro Z hn hZ
    have ne : ∅ ⊂ Z := lt_of_le_of_ne (Set.empty_subset _) fun q => by rw [← q, rk_empty] at hn; omega
    obtain ⟨H, -, hH⟩ := coatom hZ _ ∅ rfl h0 ne
    have h1 := ih H (by have := hH.2.2; omega) hH.1
    have h2 := face_rk_lt ((h H).1 hH.1) (s.injective.image_strictMono hH.2.1)
    have := hH.2.2
    omega

theorem Aut.rk_eq [Finite V] (h0 : Vf x ∅) {s : V ≃ V} (h : Aut x s) {Z : Set V} (hZ : Vf x Z) : rk x (s '' Z) = rk x Z := by
  have h1 := h.rk_le h0 _ Z rfl hZ
  have h2 := h.symm.rk_le h0 _ (s '' Z) rfl ((h Z).1 hZ)
  rw [Equiv.symm_image_image] at h2
  omega

theorem Aut.cov [Finite V] (h0 : Vf x ∅) {s : V ≃ V} (h : Aut x s) {H K : Set V} (hK : Vf x K) (hH : Cov x H K) : Cov x (s '' H) (s '' K) :=
  ⟨(h H).1 hH.1, s.injective.image_strictMono hH.2.1, by rw [h.rk_eq h0 hH.1, h.rk_eq h0 hK]; exact hH.2.2⟩

theorem image_of_fix {s : V ≃ V} {F : Set V} (h : ∀ i ∈ F, s i = i) : s '' F = F := by
  ext i
  constructor
  · rintro ⟨j, hj, rfl⟩; rw [h j hj]; exact hj
  · exact fun hi => ⟨i, hi, h i hi⟩

/-- PROPAGATION: an automorphism that keeps the face `K` and fixes each vertex of a facet of `K` fixes each vertex of `K` -/
theorem fix_face [Finite V] (h0 : Vf x ∅) (h1 : ∀ i, Vf x {i}) {s : V ≃ V} (hs : Aut x s) :
    ∀ (n : ℕ) (K R : Set V), rk x K = n → Vf x K → s '' K = K → Cov x R K → (∀ i ∈ R, s i = i) → ∀ i ∈ K, s i = i := by
  intro n
  induction n with
  | zero => intro K R hn _ _ hR; have := hR.2.2; omega
  | succ n ih =>
    intro K R hn hK sK hR fR i hi
    have all := conn h0 hK (fun F => Cov x F K ∧ ∀ i ∈ F, s i = i) (fun F h => h.1) (F0 := R) ⟨hR, fR⟩ (by
      rintro F H ⟨hF, fF⟩ hH hFH
      have ne : F ≠ H := fun q => by have := hFH.2.2; rw [q, Set.inter_self] at this; omega
      have sF := image_of_fix fF
      have hsH : Cov x (s '' H) K := by have := hs.cov h0 hK hH; rwa [sK] at this
      have sub : F ∩ H ⊆ s '' H := fun j hj => ⟨j, hj.2, fF j hj.1⟩
      have sH : s '' H = H := by
        rcases two hF hH hsH hFH.1 Set.inter_subset_left Set.inter_subset_right sub (by have := hFH.2.2; have := hF.2.2; omega) ne with q | q
        · exact absurd (s.injective.image_injective (sF.trans q.symm)) ne
        · exact q
      have cH : Cov x (F ∩ H) H := by
        have a := hFH.2.2; have b := hF.2.2; have c := hH.2.2
        exact ⟨hFH.1, lt_of_le_of_ne Set.inter_subset_right (fun q => by rw [q] at a; omega), by omega⟩
      exact ⟨hH, ih H (F ∩ H) (by have := hH.2.2; omega) hH.1 sH cH fun j hj => fF j hj.1⟩)
    by_cases q : {i} = K
    · rw [← q, Set.image_singleton] at sK
      exact Set.singleton_injective sK
    · obtain ⟨F, a, b⟩ := coatom hK _ {i} rfl (h1 i) (lt_of_le_of_ne (Set.singleton_subset_iff.2 hi) q)
      exact (all F b).2 i (a rfl)

end PT4.Mk
