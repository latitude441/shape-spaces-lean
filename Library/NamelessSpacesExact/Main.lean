/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpacesExact.BoundedModel

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Theorem A (iii) and (iv), relative to Theorem 6.1. The triangulation theorem of Lojasiewicz (1964) is the named hypothesis Lojasiewicz.

triangulate. The hypothesis gives a finite geometric complex K and a homeomorphism tau from the union of its simplices to the closure of B. Pass to the table of K on the finite set U of its vertices: the map x -> sum of x_u u is a continuous bijection from the compact space of the table to the union of the simplices of K, because open simplices with a common point are equal and the vertices of a simplex are affinely independent.
to_complex. Let B be bounded, semialgebraic and open in its closure, and let L be the set of the simplices whose open simplex goes outside B. The complement of B in its closure is closed. If F is in L and F' is a non-empty subset of F, each point of the open simplex of F' is a limit of points of the open simplex of F: go to the centre of F. So F' is in L. So L is a subcomplex, and tau takes the points of |K| outside |L| to B.
nameless_complex. The space of the classes without names is homeomorphic to a bounded, locally closed semialgebraic set; use to_complex.
nameless_spaces. One direction is nameless_complex. For the other one use the theorem on complexes, for a dimension that is at least 4 and at least the number of the names of the complex.

=== STATEMENTS
* nameless_complex : If Lojasiewicz holds, then for each polytope of any dimension the space of the classes without names is homeomorphic to |K| - |L| for a finite complex K and a subcomplex L, which can be empty.
* nameless_spaces : If Lojasiewicz holds, then a non-empty topological space is homeomorphic to the space of the classes without names of some polytope of some dimension if and only if it is homeomorphic to |K| - |L| for a finite complex K and a subcomplex L.
* nameless_spaces_exact : The conjunction of the theorem on bounded semialgebraic sets, which has no hypothesis, and of the implications from Lojasiewicz to the statements of nameless_complex and nameless_spaces.
* to_complex : If Lojasiewicz holds, each bounded semialgebraic set over Q that is locally closed is homeomorphic to |K| - |L| for a finite complex K and a subcomplex L.
-/

/-! # Nameless spaces exact

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.G MvPolynomial Set Topology

namespace PT4.Cor

open PU6 (IsPolytope IsCombIso IsProjIso)

open PT4.Sa (SemiAlg)

/-! ## 1. The cited theorem -/
/-- semialgebraic in the usual sense: a finite union of sets given by finitely many real polynomial equations and strict inequalities -/
def SaReal {ν : Type} (B : Set (ν → ℝ)) : Prop :=
  ∃ F : Set (Set (ν → ℝ)), F.Finite ∧ (∀ A ∈ F, ∃ E P : Finset (MvPolynomial ν ℝ), A = {x | (∀ f ∈ E, eval x f = 0) ∧ ∀ f ∈ P, 0 < eval x f}) ∧ B = ⋃₀ F

/-- the open simplex on the finite set s of points -/
def OpenS {ν : Type} (s : Finset (ν → ℝ)) : Set (ν → ℝ) := {x | ∃ c : (ν → ℝ) → ℝ, (∀ p ∈ s, 0 < c p) ∧ ∑ p ∈ s, c p = 1 ∧ ∑ p ∈ s, c p • p = x}

/-- THE CITED THEOREM (S. Lojasiewicz 1964, p. 464, Theorem 3), for one set B -/
def Lojasiewicz : Prop :=
  ∀ (ν : Type) [Finite ν] (B : Set (ν → ℝ)), Bornology.IsBounded B → SaReal B →
    ∃ (K : Geometry.SimplicialComplex ℝ (ν → ℝ)) (τ : K.space ≃ₜ _root_.closure B), K.faces.Finite ∧
      ∀ s ∈ K.faces, (∀ x : K.space, x.1 ∈ OpenS s → (τ x : ν → ℝ) ∈ B) ∨ ∀ x : K.space, x.1 ∈ OpenS s → (τ x : ν → ℝ) ∉ B

theorem saReal {ν : Type} {B : Set (ν → ℝ)} (h : SemiAlg B) : SaReal B := by
  classical
  obtain ⟨F, h1, h2, h3⟩ := h
  refine ⟨F, h1, fun A hA => ?_, h3⟩
  obtain ⟨E, P, rfl⟩ := h2 A hA
  refine ⟨E.image (map (algebraMap ℚ ℝ)), P.image (map (algebraMap ℚ ℝ)), ?_⟩
  ext x
  have e : ∀ f : MvPolynomial ν ℚ, aeval x f = eval x (map (algebraMap ℚ ℝ) f) := fun f => by rw [aeval_def, eval₂_eq_eval_map]
  simp only [mem_ofPred_eq, Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, e]

section geo

variable {ν : Type} (K : Geometry.SimplicialComplex ℝ (ν → ℝ)) (U : Finset (ν → ℝ))

/-- the scheme of K on the points of U -/
def sch : Set (Finset U) := {F | F.map (Function.Embedding.subtype _) ∈ K.faces}

theorem sch_cx : Cx (sch K U) := fun F hF => by
  have h1 := K.nonempty_of_mem_faces hF
  refine ⟨by simpa using h1, fun F' h h' => K.down_closed hF (Finset.map_subset_map.2 h) (by simpa using h')⟩

variable {K U}

/-- the point with the coordinates x -/
def gp (x : U → ℝ) : ν → ℝ := ∑ u, x u • u.1

theorem gp_cont : Continuous (gp : (U → ℝ) → ν → ℝ) := continuous_finsetSum _ fun u _ => (continuous_apply u).smul continuous_const

theorem gp_open {x : U → ℝ} {F : Finset U} (h0 : ∀ i, 0 ≤ x i) (h1 : ∑ i, x i = 1) (hF : ∀ i, i ∈ F ↔ x i ≠ 0) : gp x ∈ OpenS (F.map (Function.Embedding.subtype _)) := by
  classical
  have e : ∀ p : U, Function.extend Subtype.val x 0 p.1 = x p := fun p => Subtype.val_injective.extend_apply _ _ _
  refine ⟨Function.extend Subtype.val x 0, fun p hp => ?_, ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hp
    show 0 < Function.extend Subtype.val x 0 u.1
    rw [e]; exact lt_of_le_of_ne (h0 u) ((hF u).1 hu).symm
  · rw [Finset.sum_map]
    show ∑ u ∈ F, Function.extend Subtype.val x 0 u.1 = 1
    simp only [e]
    rw [← h1]; exact Finset.sum_subset (Finset.subset_univ F) fun u _ hu => by by_contra h; exact hu ((hF u).2 h)
  · rw [Finset.sum_map]
    show ∑ u ∈ F, Function.extend Subtype.val x 0 u.1 • u.1 = _
    simp only [e]
    exact Finset.sum_subset (Finset.subset_univ F) fun u _ hu => by
      have : x u = 0 := by by_contra h; exact hu ((hF u).2 h)
      rw [this, zero_smul]

theorem openS_hull {s : Finset (ν → ℝ)} {x : ν → ℝ} (h : x ∈ OpenS s) : x ∈ convexHull ℝ (s : Set (ν → ℝ)) := by
  obtain ⟨c, h1, h2, h3⟩ := h
  rw [Finset.mem_convexHull']
  exact ⟨c, fun p hp => (h1 p hp).le, h2, h3⟩

/-- the coordinates in a face are unique -/
theorem unique_co {s : Finset (ν → ℝ)} (hs : s ∈ K.faces) {a b : (ν → ℝ) → ℝ} (h1 : ∑ p ∈ s, a p = ∑ p ∈ s, b p) (h2 : ∑ p ∈ s, a p • p = ∑ p ∈ s, b p • p) : ∀ p ∈ s, a p = b p := by
  have h := K.indep hs
  rw [affineIndependent_iff] at h
  intro p hp
  have := h Finset.univ (fun q : s => a q.1 - b q.1) (by
    rw [Finset.sum_sub_distrib, Finset.sum_coe_sort s a, Finset.sum_coe_sort s b, h1, sub_self]) (by
    simp only [sub_smul]
    rw [Finset.sum_sub_distrib, Finset.sum_coe_sort s fun q => a q • q, Finset.sum_coe_sort s fun q => b q • q, h2, sub_self]) ⟨p, hp⟩ (Finset.mem_univ _)
  linarith

/-- open simplices of two faces with a common point are equal -/
theorem open_sub {s t : Finset (ν → ℝ)} (hs : s ∈ K.faces) (ht : t ∈ K.faces) {x : ν → ℝ} (h1 : x ∈ OpenS s) (h2 : x ∈ OpenS t) : s ⊆ t := by
  classical
  have h3 := K.inter_subset_convexHull hs ht ⟨openS_hull h1, openS_hull h2⟩
  rw [← Finset.coe_inter, Finset.mem_convexHull'] at h3
  obtain ⟨c, c1, c2, c3⟩ := h3
  obtain ⟨a, a1, a2, a3⟩ := h1
  intro p hp
  by_contra hpt
  have e : ∀ {E : Type} [AddCommMonoid E] (f : (ν → ℝ) → E), ∑ q ∈ s, (if q ∈ t then f q else 0) = ∑ q ∈ s ∩ t, f q := fun f => by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
  have := unique_co hs (a := a) (b := fun q => if q ∈ t then c q else 0) (by rw [e, a2, c2]) (by simp only [ite_smul, zero_smul]; rw [e fun q => c q • q, a3, c3]) p hp
  simp only [ite_eq_right hpt] at this
  exact (a1 p hp).ne' this

theorem gp_mem {x : U → ℝ} (hx : x ∈ Sp (sch K U)) : gp x ∈ K.space := by
  obtain ⟨h0, h1, F, hF, h2⟩ := hx
  exact K.convexHull_subset_space hF (openS_hull (gp_open h0 h1 h2))

theorem gp_inj {x y : U → ℝ} (hx : x ∈ Sp (sch K U)) (hy : y ∈ Sp (sch K U)) (h : gp x = gp y) : x = y := by
  classical
  obtain ⟨h0, h1, F, hF, h2⟩ := hx
  obtain ⟨g0, g1, G, hG, g2⟩ := hy
  have a := gp_open h0 h1 h2
  have b := gp_open g0 g1 g2
  rw [← h] at b
  have e : F = G := Finset.map_injective _ ((open_sub hF hG a b).antisymm (open_sub hG hF b a))
  subst e
  have ex : ∀ (z : U → ℝ) (p : U), Function.extend Subtype.val z 0 p.1 = z p := fun z p => Subtype.val_injective.extend_apply _ _ _
  have sm : ∀ z : U → ℝ, (∀ i, i ∈ F ↔ z i ≠ 0) → ∑ p ∈ F.map (Function.Embedding.subtype _), Function.extend Subtype.val z 0 p = ∑ i, z i ∧ ∑ p ∈ F.map (Function.Embedding.subtype _), Function.extend Subtype.val z 0 p • p = gp z := fun z hz => by
    rw [Finset.sum_map, Finset.sum_map]
    simp only [Function.Embedding.subtype_apply, ex]
    exact ⟨Finset.sum_subset (Finset.subset_univ F) fun u _ hu => by by_contra h; exact hu ((hz u).2 h),
      Finset.sum_subset (Finset.subset_univ F) fun u _ hu => by
        have : z u = 0 := by by_contra h; exact hu ((hz u).2 h)
        rw [this, zero_smul]⟩
  have k := unique_co hF (a := Function.extend Subtype.val x 0) (b := Function.extend Subtype.val y 0) (by rw [(sm x h2).1, (sm y g2).1, h1, g1]) (by rw [(sm x h2).2, (sm y g2).2, h])
  funext u
  by_cases hu : u ∈ F
  · have := k u.1 (Finset.mem_map.2 ⟨u, hu, rfl⟩)
    rwa [ex, ex] at this
  · have a1 : x u = 0 := by by_contra h; exact hu ((h2 u).2 h)
    have a2 : y u = 0 := by by_contra h; exact hu ((g2 u).2 h)
    rw [a1, a2]

theorem gp_surj (hU : ∀ s ∈ K.faces, s ⊆ U) {z : ν → ℝ} (hz : z ∈ K.space) : ∃ x ∈ Sp (sch K U), gp x = z := by
  classical
  obtain ⟨s, hs, h⟩ := K.mem_space_iff.1 hz
  rw [Finset.mem_convexHull'] at h
  obtain ⟨c, c1, c2, c3⟩ := h
  let x : U → ℝ := fun u => if u.1 ∈ s then c u.1 else 0
  have sm : ∀ {E : Type} [AddCommMonoid E] (f : (ν → ℝ) → E), ∑ u : U, (if u.1 ∈ s then f u.1 else 0) = ∑ q ∈ s, f q := fun f => by
    rw [Finset.sum_coe_sort U fun q => if q ∈ s then f q else 0, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hU s hs)]
  have x0 : ∀ u, 0 ≤ x u := fun u => by
    show 0 ≤ ite _ _ _
    split_ifs with h
    · exact c1 _ h
    · exact le_rfl
  have x1 : ∑ u, x u = 1 := by rw [← c2]; exact sm c
  refine ⟨x, ⟨x0, x1, Finset.univ.filter fun u => x u ≠ 0, ?_, fun u => by simp⟩, ?_⟩
  · refine K.down_closed hs (fun p hp => ?_) ?_
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hp
      by_contra h
      exact (Finset.mem_filter.1 hu).2 (ite_eq_right h)
    · rw [Finset.map_nonempty]
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      have : ∑ u, x u = 0 := Finset.sum_eq_zero fun u hu => not_not.1 (h hu)
      rw [x1] at this; exact one_ne_zero this
  · rw [← c3]
    show ∑ u : U, x u • u.1 = _
    rw [← sm fun q => c q • q]
    exact Finset.sum_congr rfl fun u _ => by show (ite _ _ _ : ℝ) • _ = _; split_ifs <;> simp

end geo

theorem sp_iff {ι : Type} [Fintype ι] {K : Set (Finset ι)} (hK : Cx K) (x : ι → ℝ) : x ∈ Sp K ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∃ F ∈ K, ∀ i, i ∉ F → x i = 0 := by
  classical
  constructor
  · rintro ⟨h0, h1, F, hF, h⟩
    exact ⟨h0, h1, F, hF, fun i hi => by by_contra h'; exact hi ((h i).2 h')⟩
  · rintro ⟨h0, h1, F, hF, h⟩
    refine ⟨h0, h1, Finset.univ.filter fun i => x i ≠ 0, (hK F hF).2 _ (fun i hi => ?_) ?_, fun i => by simp⟩
    · by_contra h'; exact (Finset.mem_filter.1 hi).2 (h i h')
    · by_contra h'
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h'
      rw [Finset.sum_eq_zero fun u hu => not_not.1 (h' hu)] at h1
      exact zero_ne_one h1

theorem sp_compact {ι : Type} [Fintype ι] {K : Set (Finset ι)} (hK : Cx K) : IsCompact (Sp K) := by
  have e : Sp K = {x | ∀ i, 0 ≤ x i} ∩ ({x | ∑ i, x i = 1} ∩ ⋃ F ∈ K, {x | ∀ i, i ∉ F → x i = 0}) := by
    ext x; rw [sp_iff hK]; simp
  have c : IsClosed (Sp K) := by
    rw [e]
    refine IsClosed.inter ?_ ((isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const).inter (K.toFinite.isClosed_biUnion fun F _ => ?_))
    · simp only [ofPred_forall]; exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · simp only [ofPred_forall]; exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const
  refine Metric.isCompact_of_isClosed_isBounded c ((Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := 1)).subset fun x hx => ?_)
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 i), ← hx.2.1]
  exact Finset.single_le_sum (f := x) (fun j _ => hx.1 j) (Finset.mem_univ i)

/-! ## 3. From the cited theorem to a complex without a subcomplex -/
/-- a finite complex K on names, with a homeomorphism to the closure of B for which each open simplex goes into B or outside B -/
theorem triangulate (L3 : Lojasiewicz) {ν : Type} [Finite ν] {B : Set (ν → ℝ)} (h1 : Bornology.IsBounded B) (h2 : SemiAlg B) :
    ∃ (ι : Type) (_ : Fintype ι) (K : Set (Finset ι)) (τ : Sp K ≃ₜ _root_.closure B), Cx K ∧ ∀ x y : Sp K, (∀ i, x.1 i ≠ 0 ↔ y.1 i ≠ 0) → ((τ x : ν → ℝ) ∈ B ↔ (τ y : ν → ℝ) ∈ B) := by
  classical
  obtain ⟨K, τ, hK, hB⟩ := L3 ν B h1 (saReal h2)
  let U : Finset (ν → ℝ) := hK.toFinset.biUnion id
  have hU : ∀ s ∈ K.faces, s ⊆ U := fun s hs => Finset.subset_biUnion_of_mem id (hK.mem_toFinset.2 hs)
  have : CompactSpace (Sp (sch K U)) := isCompact_iff_compactSpace.1 (sp_compact (sch_cx K U))
  let g : Sp (sch K U) → K.space := fun x => ⟨gp x.1, gp_mem x.2⟩
  have hg : Function.Bijective g := ⟨fun x y h => Subtype.ext (gp_inj x.2 y.2 (congrArg Subtype.val h)), fun z => by
    obtain ⟨x, hx, h⟩ := gp_surj hU z.2
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩⟩
  have cg : Continuous g := (gp_cont.comp continuous_subtype_val).subtype_mk _
  let G : Sp (sch K U) ≃ₜ K.space := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg) cg
  refine ⟨U, inferInstance, sch K U, G.trans τ, sch_cx K U, fun x y h => ?_⟩
  obtain ⟨h0, h1, F, hF, h2⟩ := x.2
  obtain ⟨g0, g1, -⟩ := y.2
  have a : (G x).1 ∈ OpenS _ := gp_open h0 h1 h2
  have b : (G y).1 ∈ OpenS _ := gp_open (F := F) g0 g1 fun i => (h2 i).trans (h i)
  rcases hB _ hF with h | h
  · exact ⟨fun _ => h _ b, fun _ => h _ a⟩
  · exact ⟨fun k => (h _ a k).elim, fun k => (h _ b k).elim⟩

/-- a bounded, locally closed semialgebraic set is a finite complex without a subcomplex -/
theorem to_complex (L3 : Lojasiewicz) {ν : Type} [Finite ν] {B : Set (ν → ℝ)} (h1 : Bornology.IsBounded B) (h2 : SemiAlg B) (h3 : IsLocallyClosed B) :
    ∃ (ι : Type) (_ : Fintype ι) (K L : Set (Finset ι)), Cx K ∧ Cx L ∧ L ⊆ K ∧ Nonempty (B ≃ₜ (Sp K \ Sp L : Set (ι → ℝ))) := by
  classical
  obtain ⟨ι, fι, K, τ, hK, hτ⟩ := triangulate L3 h1 h2
  let L : Set (Finset ι) := {F | F ∈ K ∧ ∀ x : Sp K, (∀ i, i ∈ F ↔ x.1 i ≠ 0) → (τ x : ν → ℝ) ∉ B}
  -- the part outside B is closed
  have cl : IsClosed {x : Sp K | (τ x : ν → ℝ) ∉ B} := by
    have o : IsOpen (Subtype.val ⁻¹' B : Set (_root_.closure B)) := h3.isOpen_preimage_val_closure
    exact (o.preimage τ.continuous).isClosed_compl
  have hL : Cx L := fun F hF => by
    refine ⟨(hK F hF.1).1, fun F' h h' => ⟨(hK F hF.1).2 F' h h', fun x hx => ?_⟩⟩
    -- the centre of F, and the segment from it to x
    let c : ι → ℝ := fun i => if i ∈ F then (F.card : ℝ)⁻¹ else 0
    have cF : (0 : ℝ) < F.card := by exact_mod_cast (hK F hF.1).1.card_pos
    have c0 : ∀ i, 0 ≤ c i := fun i => by show 0 ≤ ite _ _ _; split_ifs <;> positivity
    have c1 : ∑ i, c i = 1 := by
      show ∑ i, ite _ _ _ = _
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ cF.ne']
    have cz : ∀ i, i ∉ F → c i = 0 := fun i hi => ite_eq_right hi
    have cp : ∀ i, i ∈ F → 0 < c i := fun i hi => by show 0 < ite _ _ _; rw [ite_eq_left hi]; positivity
    let z : ℝ → ι → ℝ := fun t i => (1 - t) * x.1 i + t * c i
    have xz : ∀ i, i ∉ F → x.1 i = 0 := fun i hi => by by_contra k; exact hi (h ((hx i).2 k))
    have zs : ∀ t ∈ Icc (0 : ℝ) 1, z t ∈ Sp K := fun t ht => (sp_iff hK _).2 ⟨fun i => add_nonneg (mul_nonneg (by linarith [ht.2]) (x.2.1 i)) (mul_nonneg ht.1 (c0 i)), by
      show ∑ i, ((1 - t) * x.1 i + t * c i) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, x.2.2.1, c1]; ring, F, hF.1, fun i hi => by show (1 - t) * x.1 i + t * c i = 0; rw [xz i hi, cz i hi]; ring⟩
    let Z : Icc (0 : ℝ) 1 → Sp K := fun t => ⟨z t.1, zs t.1 t.2⟩
    have cZ : Continuous Z := Continuous.subtype_mk (continuous_pi fun i => by fun_prop) _
    have Z0 : Z ⟨0, by simp⟩ = x := Subtype.ext (funext fun i => by show (1 - 0) * x.1 i + 0 * c i = _; ring)
    have hZ : ∀ t : Icc (0 : ℝ) 1, 0 < t.1 → (τ (Z t) : ν → ℝ) ∉ B := fun t ht => hF.2 _ fun i => by
      show _ ↔ (1 - t.1) * x.1 i + t.1 * c i ≠ 0
      constructor
      · exact fun hi => (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [t.2.2]) (x.2.1 i)) (mul_pos ht (cp i hi))).ne'
      · intro k
        by_contra hi
        exact k (by rw [xz i hi, cz i hi]; ring)
    have cc : IsClosed (Z ⁻¹' {x : Sp K | (τ x : ν → ℝ) ∉ B}) := cl.preimage cZ
    have dd : Dense {t : Icc (0 : ℝ) 1 | 0 < t.1} := by
      intro t
      rw [mem_closure_iff_seq_limit]
      refine ⟨fun n => ⟨max t.1 (1 / ((n : ℝ) + 1)), le_max_of_le_left t.2.1, max_le t.2.2 (by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])⟩, fun n => lt_max_of_lt_right (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity), ?_⟩
      rw [tendsto_subtype_rng]
      have := (tendsto_const_nhds (x := t.1)).max tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [max_eq_left t.2.1] at this
    have all : _root_.closure {t : Icc (0 : ℝ) 1 | 0 < t.1} ⊆ Z ⁻¹' {x : Sp K | (τ x : ν → ℝ) ∉ B} := closure_minimal (fun t ht => hZ t ht) cc
    have := all (dd ⟨0, by simp⟩)
    have k : (τ (Z ⟨0, by simp⟩) : ν → ℝ) ∉ B := this
    rwa [Z0] at k
  have mem : ∀ x : Sp K, x.1 ∈ Sp L ↔ (τ x : ν → ℝ) ∉ B := fun x => by
    obtain ⟨h0, h1, F, hF, h⟩ := x.2
    constructor
    · rintro ⟨-, -, F', hF', h'⟩
      exact hF'.2 x h'
    · intro k
      exact ⟨h0, h1, F, ⟨hF, fun y hy => fun hB => k ((hτ x y fun i => (h i).symm.trans (hy i)).2 hB)⟩, h⟩
  let a : (Sp K \ Sp L : Set (ι → ℝ)) → Sp K := fun x => ⟨x.1, x.2.1⟩
  have ca : Continuous a := continuous_subtype_val.subtype_mk _
  let b : B → _root_.closure B := fun y => ⟨y.1, subset_closure y.2⟩
  have cb : Continuous b := continuous_subtype_val.subtype_mk _
  have ha : ∀ x, (τ (a x) : ν → ℝ) ∈ B := fun x => by by_contra k; exact x.2.2 ((mem (a x)).2 k)
  have hb : ∀ y, (τ.symm (b y)).1 ∈ Sp K \ Sp L := fun y => ⟨(τ.symm (b y)).2, fun k => by
    have := (mem _).1 k
    rw [τ.apply_symm_apply] at this
    exact this y.2⟩
  let f : (Sp K \ Sp L : Set (ι → ℝ)) → B := fun x => ⟨(τ (a x)).1, ha x⟩
  let g : B → (Sp K \ Sp L : Set (ι → ℝ)) := fun y => ⟨(τ.symm (b y)).1, hb y⟩
  have cf : Continuous f := (continuous_subtype_val.comp (τ.continuous.comp ca)).subtype_mk _
  have cg : Continuous g := (continuous_subtype_val.comp (τ.symm.continuous.comp cb)).subtype_mk _
  have fg : ∀ y, f (g y) = y := fun y => Subtype.ext (by show (τ (τ.symm (b y))).1 = (b y).1; rw [τ.apply_symm_apply])
  have gf : ∀ x, g (f x) = x := fun x => Subtype.ext (by show (τ.symm (τ (a x))).1 = (a x).1; rw [τ.symm_apply_apply])
  exact ⟨ι, fι, K, L, hK, hL, fun F hF => hF.1, ⟨⟨⟨g, f, fg, gf⟩, cg, cf⟩⟩⟩

/-! ## 4. G3 and G4 -/
/-- G3, second part -/
def NamelessComplex : Prop :=
  ∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → ∃ (ι : Type) (_ : Fintype ι) (K L : Set (Finset ι)), Cx K ∧ Cx L ∧ L ⊆ K ∧ Nonempty (Cls0 v ≃ₜ (Sp K \ Sp L : Set (ι → ℝ)))

/-- G4 -/
def NamelessSpaces : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Nonempty X], (∃ (d : ℕ) (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), IsPolytope v ∧ Nonempty (Cls0 v ≃ₜ X)) ↔
    ∃ (ι : Type) (_ : Fintype ι) (K L : Set (Finset ι)), Cx K ∧ Cx L ∧ L ⊆ K ∧ Nonempty (X ≃ₜ (Sp K \ Sp L : Set (ι → ℝ)))

theorem nameless_complex (L3 : Lojasiewicz) : NamelessComplex := by
  intro d V _ v hv
  obtain ⟨κ, _, T, a, b, c, ⟨H⟩⟩ := nameless_sets d V v hv
  obtain ⟨ι, fι, K, L, h1, h2, h3, ⟨H'⟩⟩ := to_complex L3 c a b
  exact ⟨ι, fι, K, L, h1, h2, h3, ⟨H.trans H'⟩⟩

theorem nameless_spaces (L3 : Lojasiewicz) : NamelessSpaces := by
  intro X _ _
  constructor
  · rintro ⟨d, V, fV, v, hv, ⟨H⟩⟩
    obtain ⟨ι, fι, K, L, h1, h2, h3, ⟨H'⟩⟩ := nameless_complex L3 d V v hv
    exact ⟨ι, fι, K, L, h1, h2, h3, ⟨H.symm.trans H'⟩⟩
  · rintro ⟨ι, fι, K, L, h1, h2, h3, ⟨H⟩⟩
    obtain ⟨V, fV, v, -, hv, ⟨H'⟩⟩ := corollaries_G.2 (Fintype.card ι + 4) (Fintype.card ι) (by omega) (by omega) ι K L h1 h2 h3 (fun F _ => (Finset.card_le_univ F).trans (Nat.le_succ _)) (by
      obtain ⟨x⟩ := ‹Nonempty X›
      exact ⟨_, (H x).2⟩) 0
    exact ⟨_, V, fV, v, hv, ⟨H'.trans H.symm⟩⟩

/-- G3, first part (no hypothesis: locally compact, and a bounded, locally closed semialgebraic set), G3 and G4 (each under the named hypothesis `Lojasiewicz`) in one theorem; -/
theorem nameless_spaces_exact : (∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → LocallyCompactSpace (Cls0 v)) ∧ NamelessSets ∧ (Lojasiewicz → NamelessComplex) ∧ (Lojasiewicz → NamelessSpaces) :=
  ⟨fun d V _ v hv => by
    obtain ⟨κ, f, T, a, b, c, ⟨H⟩⟩ := nameless_sets d V v hv
    have := b.locallyCompactSpace
    exact H.isClosedEmbedding.locallyCompactSpace, nameless_sets, nameless_complex, nameless_spaces⟩

end PT4.Cor
