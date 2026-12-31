/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.MirrorDimensionFour
public import NamelessShapes.DiagonalLemma
public import Library.MarkedSym.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

One polygon that the whole group preserves, in dimension four, over a compact space (Corollary 8.15)

=== HAND PROOF
The hand proof stands in the comment of `kept_polygon`. The steps are these theorems: `ridge_of_rk` (a polygon of a 4-polytope lies in exactly two facets), `ridge_fix` (Lemma 4.1 for a flag through the polygon), `side` (the sign), `sign_realization` (Lemma 8.5 for a group of order two),
`mirror_of_chain` (four fixed points that are affinely independent leave one change of sign), `fixed_names` and `reflected_names` (the two cases), `not_compact_of_ten` (Theorem `mirror_compact_four`).

=== FIDELITY
See the comment of `kept_polygon`. The words polytope, realization, class, shape space with names and marked face are those of `Challenge.lean`. The other theorems of this file are steps and no printed statements.

Fidelity. A separate AI reader compared each Lean statement, without its name, its comments and its proof, with the printed text; the words SAME and STRONGER are the result.
* `kept_polygon` SAME.
-/

open Module Set
open PT4.G (Cls cl cl_eq cl_surj base FaceAs)
open PU6 (IsPolytope IsFace IsCombIso IsProjIso)
open PT4.Grp (combAut)
open PT4Fin (Eh hom IsFacet)
open PT4.GConv (Vf rk isFace_vf vf_univ face_rk_lt diamond vf_empty fac_sep rk_univ)
open PT4.Mk (Cov coatom two aut_iff facet_cov vertex_vf fix_face image_of_fix)
open PT4.MirC (Mirror)
open NamelessShapes.Challenge (Aut)

set_option linter.unusedSectionVars false

namespace NamelessShapes.KeptPolygon

/-! ## The dihedral group on the names -/

/-- the element of the dihedral group as a permutation of `ZMod n`: the rotation `r i` is `k ↦ k + i`, the reflection `sr i` is `k ↦ - k - i` -/
def dact (n : ℕ) : DihedralGroup n →* Equiv.Perm (ZMod n) where
  toFun g := match g with
    | .r i => Equiv.addRight i
    | .sr i => (Equiv.neg _).trans (Equiv.addRight (-i))
  map_one' := Equiv.ext fun k => add_zero k
  map_mul' g h := by
    ext1 k
    rcases g with i | i <;> rcases h with j | j <;> simp <;> ring

theorem dact_r {n : ℕ} (i k : ZMod n) : dact n (.r i) k = k + i := rfl
theorem dact_sr {n : ℕ} (i k : ZMod n) : dact n (.sr i) k = -k - i := by
  rw [sub_eq_add_neg]; rfl

theorem two_ne {n : ℕ} (hn : 3 ≤ n) : (2 : ZMod n) ≠ 0 := fun h => by
  have h' : ((2 : ℕ) : ZMod n) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact absurd (Nat.le_of_dvd (by norm_num) h') (by omega)

/-! ## Ridges: a face of codimension two and its two facets -/

section
variable {V : Type} {d : ℕ}

/-- `R` is a ridge with the two facets `A` and `B`: `R` is a face, and `A`, `B` are exactly the facets that contain `R` -/
def IsRidge (v : V → Fin d → ℝ) (R A B : Set V) : Prop := IsFace v R ∧ A ≠ B ∧ ∀ F, (IsFacet v F ∧ R ⊆ F) ↔ (F = A ∨ F = B)

/-- a ridge is a facet of its facets -/
theorem IsRidge.cov [Finite V] {v : V → Fin d → ℝ} (hv : IsPolytope v) {R A B : Set V} (h : IsRidge v R A B) : Cov (hom v) R A := by
  obtain ⟨hR, hAB, hF⟩ := h
  have a := (hF A).2 (Or.inl rfl)
  have b := (hF B).2 (Or.inr rfl)
  have cA := (facet_cov hv A).1 a.1
  have ne : R ≠ A := fun q => by
    rcases a.1.2.2 B b.1.1 (by rw [← q]; exact b.2) with e | e
    · exact hAB e.symm
    · exact b.1.2.1 e
  obtain ⟨R', h1, h2⟩ := coatom cA.1 _ R rfl ((isFace_vf v R).1 hR) (lt_of_le_of_ne a.2 ne)
  obtain ⟨H, hH, c1, -, c2, c3⟩ := diamond h2.1 cA.1 (vf_univ _) h2.2.1.1 cA.2.1
  have hr : rk (hom v) H + 1 = rk (hom v) Set.univ := by have := h2.2.2; have := cA.2.2; omega
  have fH : IsFacet v H := (facet_cov hv H).2 ⟨hH, lt_of_le_of_ne (Set.subset_univ _) (fun q => by rw [q] at hr; omega), hr⟩
  have e : R = R' := by
    refine Set.Subset.antisymm h1 fun j hj => ?_
    by_contra q
    obtain ⟨Z, z1, z2⟩ := fac_sep v R ((isFace_vf v R).1 hR) j q
    rcases (hF H).1 ⟨fH, h1.trans c1.1⟩ with r | r
    · exact h2.2.1.2 fun i hi => c2 i (by rw [r]; exact hi) hi
    · rcases (hF Z.1).1 ⟨Z.2, z1⟩ with t | t
      · rw [t] at z2; exact z2 (h2.2.1.1 hj)
      · rw [t, ← r] at z2; exact z2 (c1.1 hj)
  rw [e]; exact h2

/-- a face of codimension 2 is a ridge -/
theorem ridge_of_rk [Finite V] {v : V → Fin d → ℝ} (hv : IsPolytope v) {R : Set V} (hR : IsFace v R) (hr : rk (hom v) R + 1 = d) : ∃ A B, IsRidge v R A B := by
  have hu := rk_univ hv
  have vR := (isFace_vf v R).1 hR
  obtain ⟨A, a1, a2⟩ := coatom (vf_univ (hom v)) _ R rfl vR (lt_of_le_of_ne (Set.subset_univ _) fun q => by rw [q] at hr; omega)
  obtain ⟨B, hB, b1, -, b2, b3⟩ := diamond vR a2.1 (vf_univ _) a1 a2.2.1
  have cB : Cov (hom v) B Set.univ := ⟨hB, lt_of_le_of_ne (Set.subset_univ _) (fun q => by rw [q] at b3; omega), by omega⟩
  have ne : A ≠ B := fun q => b1.2 fun i hi => b2 i hi (by rw [q]; exact hi)
  refine ⟨A, B, hR, ne, fun F => ⟨fun h => two a2 cB ((facet_cov hv F).1 h.1) vR a1 b1.1 h.2 (by omega) ne, ?_⟩⟩
  rintro (rfl | rfl)
  · exact ⟨(facet_cov hv _).2 a2, a1⟩
  · exact ⟨(facet_cov hv _).2 cB, b1.1⟩

/-- RIDGE LEMMA, first part: an automorphism that fixes each vertex of a ridge and keeps one of its two facets (as a set) is 1 -/
theorem ridge_fix [Finite V] {v : V → Fin d → ℝ} (hv : IsPolytope v) {R A B : Set V} (h : IsRidge v R A B) {s : Equiv.Perm V} (hs : IsCombIso v v s)
    (fR : ∀ i ∈ R, s i = i) (sA : s '' A = A) : s = 1 := by
  have a := (aut_iff v s).1 hs
  have cA := (facet_cov hv A).1 ((h.2.2 A).2 (Or.inl rfl)).1
  have fA := fix_face (vf_empty v) (vertex_vf hv) a _ A R rfl cA.1 sA (h.cov hv) fR
  exact Equiv.ext fun i => fix_face (vf_empty v) (vertex_vf hv) a _ Set.univ A rfl (vf_univ _) (Set.image_univ_of_surjective s.surjective) cA fA i trivial

theorem facet_image {v : V → Fin d → ℝ} {s : Equiv.Perm V} (hs : IsCombIso v v s) {F : Set V} (hF : IsFacet v F) : IsFacet v (s '' F) := by
  refine ⟨(hs F).1 hF.1, fun q => hF.2.1 ?_, fun Z hZ hsub => ?_⟩
  · exact s.injective.image_injective (q.trans (Set.image_univ_of_surjective s.surjective).symm)
  · have e : s '' (s.symm '' Z) = Z := Equiv.image_symm_image s Z
    rcases hF.2.2 (s.symm '' Z) ((hs _).2 (by rw [e]; exact hZ)) (fun i hi => ⟨s i, hsub ⟨i, hi, rfl⟩, s.symm_apply_apply i⟩) with q | q
    · left; rw [← e, q]
    · right; rw [← e, q]; exact Set.image_univ_of_surjective s.surjective

/-- an automorphism that keeps a ridge keeps its two facets or exchanges them -/
theorem ridge_facets {v : V → Fin d → ℝ} {R A B : Set V} (h : IsRidge v R A B) {s : Equiv.Perm V} (hs : IsCombIso v v s) (sR : s '' R = R) :
    (s '' A = A ∧ s '' B = B) ∨ (s '' A = B ∧ s '' B = A) := by
  have im : ∀ F, IsFacet v F ∧ R ⊆ F → s '' F = A ∨ s '' F = B := fun F hF =>
    (h.2.2 _).1 ⟨facet_image hs hF.1, by rw [← sR]; exact Set.image_mono hF.2⟩
  have inj := s.injective.image_injective
  rcases im A ((h.2.2 A).2 (Or.inl rfl)) with a | a <;> rcases im B ((h.2.2 B).2 (Or.inr rfl)) with b | b
  · exact absurd (inj (a.trans b.symm)) h.2.1
  · exact Or.inl ⟨a, b⟩
  · exact Or.inr ⟨a, b⟩
  · exact absurd (inj (a.trans b.symm)) h.2.1

/-- RIDGE LEMMA, second part: an automorphism that fixes each vertex of a ridge is 1, or it has the square 1 and exchanges the two facets -/
theorem ridge_swap [Finite V] {v : V → Fin d → ℝ} (hv : IsPolytope v) {R A B : Set V} (h : IsRidge v R A B) {s : Equiv.Perm V} (hs : IsCombIso v v s)
    (fR : ∀ i ∈ R, s i = i) : s = 1 ∨ (s ^ 2 = 1 ∧ s ≠ 1 ∧ s '' A = B ∧ s '' B = A) := by
  rcases ridge_facets h hs (image_of_fix fR) with q | q
  · exact Or.inl (ridge_fix hv h hs fR q.1)
  · right
    have e : ∀ Z : Set V, (s ^ 2 : Equiv.Perm V) '' Z = s '' (s '' Z) := fun Z => by rw [pow_two, Equiv.Perm.coe_mul, Set.image_comp]
    refine ⟨ridge_fix hv h (fun Z => ?_) (fun i hi => ?_) (by rw [e, q.1, q.2]), fun r => ?_, q⟩
    · rw [e, hs Z, hs (s '' Z)]
    · rw [pow_two, Equiv.Perm.mul_apply, fR i hi, fR i hi]
    · rw [r] at q; exact h.2.1 (by simpa using q.1)

/-- the automorphisms of the polytope `v` that keep the set `R` -/
def Stab (v : V → Fin d → ℝ) (R : Set V) : Subgroup (Equiv.Perm V) where
  carrier := {s | IsCombIso v v s ∧ s '' R = R}
  one_mem' := ⟨(Aut v).one_mem, by simp⟩
  mul_mem' {s t} hs ht := ⟨(Aut v).mul_mem hs.1 ht.1, by rw [Equiv.Perm.coe_mul, Set.image_comp, ht.2, hs.2]⟩
  inv_mem' {s} hs := ⟨(Aut v).inv_mem hs.1, by
    conv_lhs => rw [← hs.2]
    rw [← Set.image_comp, ← Equiv.Perm.coe_mul, inv_mul_cancel, Equiv.Perm.coe_one, Set.image_id]⟩

open Classical in
/-- the sign: `1` if the two facets of the ridge are kept, `-1` if they are exchanged -/
noncomputable def side {v : V → Fin d → ℝ} {R A B : Set V} (h : IsRidge v R A B) : Stab v R →* ℤˣ where
  toFun s := if s.1 '' A = A then 1 else -1
  map_one' := by simp
  map_mul' s t := by
    have e : ∀ Z : Set V, ((s * t).1 : Equiv.Perm V) '' Z = s.1 '' (t.1 '' Z) := fun Z => by rw [Subgroup.coe_mul, Equiv.Perm.coe_mul, Set.image_comp]
    rw [e]
    have n1 := h.2.1
    have n2 := h.2.1.symm
    rcases ridge_facets h s.2.1 s.2.2 with q | q <;> rcases ridge_facets h t.2.1 t.2.2 with r | r <;> simp [q, r, n2]

theorem side_spec {v : V → Fin d → ℝ} {R A B : Set V} (h : IsRidge v R A B) (s : Stab v R) :
    (side h s = 1 ∧ s.1 '' A = A ∧ s.1 '' B = B) ∨ (side h s = -1 ∧ s.1 '' A = B ∧ s.1 '' B = A) := by
  rcases ridge_facets h s.2.1 s.2.2 with q | q
  · exact Or.inl ⟨ite_eq_left q.1, q⟩
  · exact Or.inr ⟨ite_eq_right (by rw [q.1]; exact h.2.1.symm), q⟩

end

/-! ## Kept faces in a chain give a mirror -/

section
variable {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ}

/-- vectors z j with forms ψ j that are 0 on the earlier ones and not 0 at z j are independent -/
theorem indep_of_forms {E : Type} [AddCommGroup E] [Module ℝ E] {m : ℕ} (z : Fin m → E) (h : ∀ j, ∃ ψ : Dual ℝ E, (∀ i, i < j → ψ (z i) = 0) ∧ ψ (z j) ≠ 0) : LinearIndependent ℝ z := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra q
  push Not at q
  obtain ⟨j, hj, mx⟩ := Finset.exists_max_image (Finset.univ.filter fun i => c i ≠ 0) id (by obtain ⟨i, hi⟩ := q; exact ⟨i, by simp [hi]⟩)
  obtain ⟨ψ, h1, h2⟩ := h j
  have := congrArg ψ hc
  rw [map_sum, map_zero, Finset.sum_eq_single j] at this
  · rw [map_smul, smul_eq_mul] at this
    exact ((mul_eq_zero.1 this).resolve_right h2) |> (Finset.mem_filter.1 hj).2
  · intro i _ ne
    rw [map_smul, smul_eq_mul]
    rcases lt_or_gt_of_ne ne with l | l
    · rw [h1 i l, mul_zero]
    · by_cases r : c i = 0
      · rw [r, zero_mul]
      · exact absurd (mx i (by simp [r])) (not_le.2 l)
  · intro r; exact absurd (Finset.mem_univ j) r

/-- an involution that fixes the class of `w` acts by changes of signs on some realization in this class (Lemma 8.5 for a group of order two) -/
theorem sign_realization (hv : IsPolytope v) (w : PT4.G.Real v) {s : Equiv.Perm V} (s1 : s ≠ 1) (s2 : s * s = 1) (hs : IsProjIso w.1 w.1 s) :
    ∃ (w' : PT4.G.Real v) (R : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)), cl w' = cl w ∧ ∀ a, R (w'.1 a) = w'.1 (s a) := by
  let φ : (Fin 1 → ℤˣ) →* Equiv.Perm V :=
    { toFun := fun u => if u 0 = 1 then 1 else s
      map_one' := by simp
      map_mul' := fun u u' => by
        rcases Int.units_eq_one_or (u 0) with h | h <;> rcases Int.units_eq_one_or (u' 0) with h' | h' <;> simp [h, h', s2] }
  have φs : φ (fun _ => -1) = s := by show (if (-1 : ℤˣ) = 1 then 1 else s) = s; rw [ite_eq_right (by decide)]
  have inj : Function.Injective φ := (injective_iff_map_eq_one φ).2 fun u hu => funext fun i => by
    have h : (if u 0 = 1 then (1 : Equiv.Perm V) else s) = 1 := hu
    rw [Subsingleton.elim i 0]
    by_contra q
    have q : ¬ u 0 = 1 := q
    rw [ite_eq_right q] at h
    exact s1 h
  obtain ⟨-, ⟨w', χ, h1, -, h3⟩, -⟩ := NamelessShapes.Reflections.diagonal_lemma hv w φ inj fun u => by
    show IsProjIso w.1 w.1 (if u 0 = 1 then (1 : Equiv.Perm V) else s)
    split_ifs
    · exact PT4.G.proj_refl _
    · exact hs
  refine ⟨w', LinearMap.pi fun i => (((χ (fun _ => -1) i : ℤˣ) : ℤ) : ℝ) • LinearMap.proj i, h1, fun a => funext fun i => ?_⟩
  have := h3 (fun _ => -1) a i
  rw [φs] at this
  rw [this]
  simp

/-- **THE CHAIN LEMMA.** Let s /= 1, s s = 1 be a permutation of the vertices of a d-polytope that fixes the class of w. If s keeps d non-empty faces Z 0 < Z 1 < .. < Z (d-1) (each as a set), then some realization in the class of w has a mirror that acts as s -/
theorem mirror_of_chain (hv : IsPolytope v) (w : PT4.G.Real v) {s : Equiv.Perm V} (s1 : s ≠ 1) (s2 : s * s = 1) (hs : IsProjIso w.1 w.1 s) (Z : ℕ → Set V) (h0 : (Z 0).Nonempty)
    (hZ : ∀ j, j + 1 < d → Z j ⊂ Z (j + 1)) (hf : ∀ j, j < d → IsFace v (Z j)) (hk : ∀ j, j < d → s '' Z j = Z j) :
    ∃ w' : PT4.G.Real v, cl w' = cl w ∧ ∃ (h : Dual ℝ (Eh d)) (n : Fin d → ℝ), Mirror w'.1 s h n := by
  classical
  -- the group {1, s} acts by changes of signs, by the diagonal lemma
  obtain ⟨w', R, e, hR⟩ := sign_realization hv w s1 s2 hs
  refine ⟨w', e, ?_⟩
  let g : Eh d →ₗ[ℝ] Eh d := LinearMap.prodMap LinearMap.id R
  have g1 : ∀ x, (g x).1 = x.1 := fun x => rfl
  have gw : ∀ i, g (hom w'.1 i) = hom w'.1 (s i) := fun i => Prod.ext rfl (hR i)
  have sp : Submodule.span ℝ (Set.range (hom w'.1)) = ⊤ := PT4Fin.span_of_affine w'.1 w'.2.1.1
  have ss : ∀ i, s (s i) = i := fun i => by rw [← Equiv.Perm.mul_apply, s2, Equiv.Perm.one_apply]
  have gg : g ∘ₗ g = LinearMap.id := LinearMap.ext_on_range sp fun i => by rw [LinearMap.comp_apply, gw, gw, ss, LinearMap.id_apply]
  have ggx : ∀ x, g (g x) = x := fun x => LinearMap.congr_fun gg x
  -- the fixed vectors
  let z : Fin d → Eh d := fun j => ∑ i ∈ Finset.univ.filter (· ∈ Z j), hom w'.1 i
  have gz : ∀ j, g (z j) = z j := fun j => by
    show g (∑ i ∈ _, _) = ∑ i ∈ _, _
    rw [map_sum]
    simp only [gw]
    refine Finset.sum_equiv s (fun i => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    conv_rhs => rw [← hk j j.2]
    exact (s.injective.mem_set_image).symm
  have mono : ∀ j, j < d → ∀ i, i ≤ j → Z i ⊆ Z j := by
    intro j
    induction j with
    | zero => intro _ i hi; rw [Nat.le_zero.1 hi]
    | succ j ih =>
      intro hj i hi
      rcases Nat.lt_or_ge i (j + 1) with l | l
      · exact (ih (by omega) i (by omega)).trans (hZ j hj).1
      · rw [le_antisymm hi l]
  have ind : LinearIndependent ℝ z := indep_of_forms z fun j => by
    obtain ⟨j, hj⟩ := j
    have ev : ∀ (ψ : Dual ℝ (Eh d)) (i : Fin d), ψ (z i) = ∑ a ∈ Finset.univ.filter (· ∈ Z i), ψ (hom w'.1 a) := fun ψ i => map_sum _ _ _
    cases j with
    | zero =>
      refine ⟨LinearMap.fst ℝ ℝ (Fin d → ℝ), fun i hi => absurd hi (Nat.not_lt_zero _), ?_⟩
      rw [ev]
      refine (Finset.sum_pos (fun a _ => (one_pos : (0:ℝ) < 1)) ?_).ne'
      obtain ⟨a, ha⟩ := h0
      exact ⟨a, by simp [ha]⟩
    | succ j =>
      obtain ⟨ψ, p0, p1⟩ := (isFace_vf _ _).1 ((w'.2.2 (Z j)).1 (hf j (by omega)))
      rw [Equiv.coe_refl, Set.image_id] at p0 p1
      refine ⟨ψ, fun i hi => ?_, ?_⟩
      · rw [ev]
        refine Finset.sum_eq_zero fun a ha => p0 a ?_
        exact mono j (by omega) i (Nat.lt_succ_iff.1 hi) (Finset.mem_filter.1 ha).2
      · rw [ev]
        obtain ⟨a, a1, a2⟩ := Set.exists_of_ssubset (hZ j hj)
        refine (Finset.sum_pos' (fun b _ => ?_) ⟨a, by simp [a1], p1 a a2⟩).ne'
        by_cases q : b ∈ Z j
        · exact (p0 b q).ge
        · exact (p1 b q).le
  -- the fixed space is a hyperplane
  let K : Submodule ℝ (Eh d) := LinearMap.ker (g - LinearMap.id)
  have mK : ∀ x, x ∈ K ↔ g x = x := fun x => by rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  obtain ⟨i0, hi0⟩ : ∃ i, s i ≠ i := by
    by_contra q; push Not at q; exact s1 (Equiv.ext q)
  have x0 : hom w'.1 i0 ∉ K := fun q => by
    rw [mK, gw] at q
    exact hi0 (w'.2.1.2.injective (congrArg Prod.snd q))
  have sup : K ⊔ Submodule.span ℝ {hom w'.1 i0} = ⊤ := by
    have h1 : Submodule.span ℝ (Set.range z) ≤ K := Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact (mK _).2 (gz j))
    have h2 : finrank ℝ (Submodule.span ℝ (Set.range z)) = d := by rw [finrank_span_eq_card ind, Fintype.card_fin]
    have h3 := Submodule.finrank_mono h1
    have h4 : K < K ⊔ Submodule.span ℝ {hom w'.1 i0} := lt_of_le_of_ne le_sup_left fun q => x0 (by rw [q]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    have h5 := Submodule.finrank_lt_finrank_of_lt h4
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    rw [PT4Fin.finrank_Eh]; omega
  -- the form of the mirror
  obtain ⟨f, f1, f0⟩ : ∃ f : Dual ℝ (Eh d), f (hom w'.1 i0) = 1 ∧ ∀ x ∈ K, f x = 0 := by
    obtain ⟨f, a, b⟩ := Submodule.exists_dual_map_eq_bot_of_notMem x0 inferInstance
    refine ⟨(f (hom w'.1 i0))⁻¹ • f, by rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ a], fun x hx => ?_⟩
    have : f x ∈ K.map f := ⟨x, hx, rfl⟩
    rw [b, Submodule.mem_bot] at this
    rw [LinearMap.smul_apply, this, smul_zero]
  let m : Eh d := g (hom w'.1 i0) - hom w'.1 i0
  have gm : ∀ x, g x - x = f x • m := fun x => by
    have hx : x ∈ K ⊔ Submodule.span ℝ {hom w'.1 i0} := by rw [sup]; trivial
    obtain ⟨k, hk', y, hy, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [map_add, map_add, f0 k hk', map_smul, map_smul, f1, (mK k).1 hk', smul_eq_mul, mul_one, zero_add, add_sub_add_left_eq_sub, ← smul_sub]
  have m0 : m ≠ 0 := fun q => x0 ((mK _).2 (sub_eq_zero.1 q))
  have gm' : g m = - m := by show g (g _ - _) = _; rw [map_sub, ggx, neg_sub]
  have fm : f m = -2 := by
    have h1 := gm m
    rw [gm'] at h1
    have h2 : (f m + 2) • m = 0 := by rw [add_smul, ← h1, two_smul]; abel
    linarith [(smul_eq_zero.1 h2).resolve_right m0]
  have m1 : m = (0, m.2) := Prod.ext (by show (g _ - _).1 = 0; rw [Prod.fst_sub, g1, sub_self]) rfl
  refine ⟨-(1 / 2 : ℝ) • f, m.2, ?_, fun i => ?_⟩
  · rw [LinearMap.smul_apply, ← m1, fm, smul_eq_mul]; norm_num
  · have h1 := congrArg Prod.snd (gm (hom w'.1 i))
    rw [gw] at h1
    have h2 : w'.1 (s i) - w'.1 i = f (1, w'.1 i) • m.2 := h1
    rw [LinearMap.smul_apply, smul_eq_mul, eq_add_of_sub_eq h2]
    module

end

/-- a convex `n`-gon in the plane whose vertices have the names `ℤ/n` in cyclic order: the sets `{k, k+1}` are faces (edges) -/
def IsPolygon (n : ℕ) (F : ZMod n → Fin 2 → ℝ) : Prop := NamelessShapes.Challenge.IsPolytope F ∧ ∀ k, NamelessShapes.Challenge.IsFace F {k, k + 1}

/-! ## The marked polygon -/

section
variable {V : Type} [Fintype V] {v : V → Fin 4 → ℝ} {n : ℕ} {F : ZMod n → Fin 2 → ℝ} {e : ZMod n → V}

/-- a mirror in a class with a compact component leaves at most nine vertices -/
theorem not_compact_of_ten (hv : IsPolytope v) (w : PT4.G.Real v) {s : V ≃ V} {h : Dual ℝ (Eh 4)} {n : Fin 4 → ℝ} (M : Mirror w.1 s h n) (hV : 10 ≤ Fintype.card V) : ¬ IsCompact (connectedComponent (cl w)) := fun hK => by
  have := (PT4.M4.compact_component_four hv w M hK).2.1
  omega

/-- an edge of the polygon is an edge of the polytope -/
theorem edge_face (hF : IsPolygon n F) (h : FaceAs F v e) (k : ZMod n) : IsFace v {e k, e (k + 1)} := by
  have := (PT4.G.face_of_face h _).1 (hF.2 k)
  rwa [Set.image_pair] at this

/-- a convex polygon is a 2-face: the rank is 3 -/
theorem mark_rk (hF : IsPolygon n F) (h : FaceAs F v e) : rk (hom v) (Set.range e) = 3 := by
  obtain ⟨-, -, φ, c, i1, e1⟩ := h
  have h1 : Submodule.span ℝ (hom v '' Set.range e) = (Submodule.span ℝ (Set.range (hom F))).map φ := by
    rw [Submodule.map_span, ← Set.range_comp, ← Set.range_comp]
    apply le_antisymm <;> rw [Submodule.span_le]
    · rintro _ ⟨k, rfl⟩
      have : hom v (e k) = (c k)⁻¹ • φ (hom F k) := by
        rw [show φ (hom F k) = _ from (e1 k).2, smul_smul, inv_mul_cancel₀ (e1 k).1.ne', one_smul]
      rw [SetLike.mem_coe, Function.comp_apply, this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rintro _ ⟨k, rfl⟩
      have : φ (hom F k) = c k • hom v (e k) := (e1 k).2
      rw [SetLike.mem_coe, Function.comp_apply, this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  unfold rk
  rw [h1, ← (Submodule.equivMapOfInjective φ i1 _).finrank_eq, PT4Fin.span_of_affine F hF.1.1, finrank_top, PT4Fin.finrank_Eh]

theorem mark_ridge (hv : IsPolytope v) (hF : IsPolygon n F) (h : FaceAs F v e) : ∃ A B, IsRidge v (Set.range e) A B :=
  ridge_of_rk hv h.2.1 (by rw [mark_rk hF h])

/-- the chain lemma with four named faces -/
theorem mirror_of_four (hv : IsPolytope v) (w : PT4.G.Real v) {s : Equiv.Perm V} (s1 : s ≠ 1) (s2 : s * s = 1) (hs : IsProjIso w.1 w.1 s) {C D E : Set V} (c0 : C.Nonempty) (CD : C ⊂ D) (DE : D ⊂ E) (EU : E ⊂ Set.univ)
    (Cf : IsFace v C) (Df : IsFace v D) (Ef : IsFace v E) (sC : s '' C = C) (sD : s '' D = D) (sE : s '' E = E) :
    ∃ w' : PT4.G.Real v, cl w' = cl w ∧ ∃ (h : Dual ℝ (Eh 4)) (n : Fin 4 → ℝ), Mirror w'.1 s h n :=
  mirror_of_chain hv w s1 s2 hs (fun j => match j with | 0 => C | 1 => D | 2 => E | _ => Set.univ) c0
    (fun j hj => by
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl
      exacts [CD, DE, EU])
    (fun j hj => by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      exacts [Cf, Df, Ef, (isFace_vf _ _).2 (PT4.GConv.vf_univ _)])
    (fun j hj => by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      exacts [sC, sD, sE, Set.image_univ_of_surjective s.surjective])

theorem one_ne {n : ℕ} (hn : 3 ≤ n) : (1 : ZMod n) ≠ 0 := fun h => two_ne hn (by rw [← one_add_one_eq_two, h, add_zero])

/-- a third name -/
theorem third_name (hn : 3 ≤ n) (k : ZMod n) : k + 1 + 1 ≠ k ∧ k + 1 + 1 ≠ k + 1 ∧ k + 1 ≠ k :=
  ⟨fun h => two_ne hn (by rw [add_assoc, one_add_one_eq_two] at h; exact add_eq_left.1 h), fun h => one_ne hn (add_eq_left.1 h), fun h => one_ne hn (add_eq_left.1 h)⟩

theorem edge_lt (hn : 3 ≤ n) (ei : Function.Injective e) (k : ZMod n) : ({e k, e (k + 1)} : Set V) ⊂ Set.range e := by
  refine (Set.ssubset_iff_of_subset ?_).2 ⟨e (k + 1 + 1), ⟨_, rfl⟩, ?_⟩
  · rintro _ (rfl | rfl) <;> exact ⟨_, rfl⟩
  · rintro (q | q)
    · exact (third_name hn k).1 (ei q)
    · exact (third_name hn k).2.1 (ei q)

theorem ridge_lt {R A B : Set V} (h : IsRidge v R A B) : R ⊂ A ∧ A ⊂ Set.univ ∧ IsFace v A := by
  have a := (h.2.2 A).2 (Or.inl rfl)
  have b := (h.2.2 B).2 (Or.inr rfl)
  refine ⟨lt_of_le_of_ne a.2 fun q => ?_, lt_of_le_of_ne (Set.subset_univ _) a.1.2.1, a.1.1⟩
  rcases a.1.2.2 B b.1.1 (by rw [← q]; exact b.2) with r | r
  · exact h.2.1 r.symm
  · exact b.1.2.1 r

/-- **s FIXES THE NAMES.** An automorphism s /= 1 of a 4-polytope with at least 10 vertices that fixes each vertex of a marked 2-face fixes no class with a compact component -/
theorem fixed_names (hv : IsPolytope v) (hV : 10 ≤ Fintype.card V) (hn : 3 ≤ n) (hF : IsPolygon n F) (h : FaceAs F v e) {s : Equiv.Perm V} (s1 : s ≠ 1) (sc : IsCombIso v v s) (fe : ∀ k, s (e k) = e k)
    (w : PT4.G.Real v) (hs : IsProjIso w.1 w.1 s) : ¬ IsCompact (connectedComponent (cl w)) := by
  obtain ⟨A, B, hR⟩ := mark_ridge hv hF h
  have s2 : s * s = 1 := by
    rcases ridge_swap hv hR sc (by rintro _ ⟨k, rfl⟩; exact fe k) with q | q
    · exact absurd q s1
    · rw [← pow_two]; exact q.1
  have im : ∀ Z ⊆ Set.range e, s '' Z = Z := fun Z hZ => PT4.Mk.image_of_fix fun i hi => by
    obtain ⟨k, rfl⟩ := hZ hi; exact fe k
  obtain ⟨w', e', a, b, M⟩ := mirror_of_four hv w s1 s2 hs (C := {e 0}) (D := {e 0, e (0 + 1)}) (E := Set.range e) ⟨_, rfl⟩
    ((Set.ssubset_iff_of_subset (by rintro _ rfl; exact Or.inl rfl)).2 ⟨e (0 + 1), Or.inr rfl, fun q => (third_name hn 0).2.2 (h.1 q)⟩) (edge_lt hn h.1 0) ((ridge_lt hR).1.trans (ridge_lt hR).2.1)
    (PT4Fin.face_vertex v hv.2 _) (edge_face hF h 0) h.2.1 (im _ (by rintro _ rfl; exact ⟨_, rfl⟩)) (im _ (edge_lt hn h.1 0).1) (im _ le_rfl)
  rw [← e']; exact not_compact_of_ten hv w' M hV

/-- a reflection of Z/n fixes a name or exchanges two neighbours -/
theorem refl_name [NeZero n] (i : ZMod n) : ∃ k : ZMod n, -k - i = k ∨ -k - i = k + 1 := by
  have h := ZMod.natCast_zmod_val (-i)
  refine ⟨(((-i).val / 2 : ℕ) : ZMod n), ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, (-i).val / 2 = q := ⟨_, rfl⟩
  rw [hq]
  rcases Nat.mod_two_eq_zero_or_one (-i).val with r | r
  · left
    have : (-i).val = q + q := by omega
    rw [this, Nat.cast_add] at h
    linear_combination -h
  · right
    have : (-i).val = q + q + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_add, Nat.cast_one] at h
    linear_combination -h

/-- **s REFLECTS THE NAMES** and keeps a facet at the mark: the same -/
theorem reflected_names (hv : IsPolytope v) (hV : 10 ≤ Fintype.card V) (hn : 3 ≤ n) (hF : IsPolygon n F) (h : FaceAs F v e) {A B : Set V} (hR : IsRidge v (Set.range e) A B) {s : Equiv.Perm V} (s1 : s ≠ 1) (s2 : s * s = 1)
    (i : ZMod n) (fe : ∀ k, s (e k) = e (-k - i)) (sR : s '' Set.range e = Set.range e) (sA : s '' A = A) (w : PT4.G.Real v) (hs : IsProjIso w.1 w.1 s) : ¬ IsCompact (connectedComponent (cl w)) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨C, c0, cR, cf, sC⟩ : ∃ C : Set V, C.Nonempty ∧ C ⊂ Set.range e ∧ IsFace v C ∧ s '' C = C := by
    obtain ⟨k, hk | hk⟩ := refl_name i
    · refine ⟨{e k}, ⟨_, rfl⟩, ?_, PT4Fin.face_vertex v hv.2 _, by rw [Set.image_singleton, fe, hk]⟩
      exact lt_of_le_of_lt (by rintro _ rfl; exact Or.inl rfl) (edge_lt hn h.1 k)
    · refine ⟨{e k, e (k + 1)}, ⟨_, Or.inl rfl⟩, edge_lt hn h.1 k, edge_face hF h k, ?_⟩
      have : -(k + 1) - i = k := by linear_combination hk
      rw [Set.image_pair, fe, fe, hk, this, Set.pair_comm]
  obtain ⟨w', e', a, b, M⟩ := mirror_of_four hv w s1 s2 hs c0 cR (ridge_lt hR).1 (ridge_lt hR).2.1 cf h.2.1 (ridge_lt hR).2.2 sC sR sA
  rw [← e']; exact not_compact_of_ten hv w' M hV

end

/-- a class that the renaming by s fixes -/
theorem fixed_proj {V : Type} {v : V → Fin 4 → ℝ} (s : combAut v) (w : PT4.G.Real v) (h : cl (PT4.Cor.rn s w) = cl w) : IsProjIso w.1 w.1 (s : Equiv.Perm V) := by
  obtain ⟨g, k, hg⟩ := cl_eq.1 h
  refine ⟨g, fun a => k ((s : Equiv.Perm V) a), fun a => ⟨(hg _).1, ?_⟩⟩
  have := (hg ((s : Equiv.Perm V) a)).2
  rw [PT4.Cor.rn_apply] at this
  exact this

/-! ## The theorem -/

open NamelessShapes.Challenge (Realization ShapeSpace cls IsRenamed IsMarkedFace)

/-- **Words.** Let `n ≥ 3`, let a finite group `G` act on a compact space `S`, let `θ` be a homomorphism from `G` to the group `Dih(n)` of the symmetries of a regular `n`-gon, which acts on the names `ℤ/n` of its vertices, and let `p(y)`, `y` in `S`, be convex `n`-gons.
Let `P` be a 4-polytope with more than nine vertices, `s : G → Aut(P)` an isomorphism, `Θ : 𝓜(P) → S` a homeomorphism with `Θ(s(g) c) = g Θ(c)`, and `e` a list of `n` vertices of `P` with `s(g) e_k = e_(θ(g) k)` such that in every realization `w` the list `e` is a marked face with the shape `p(Θ[w])`.
Then exactly two facets `A`, `B` of `P` contain `e`. Let `χ(g) = -1` if `s(g)` exchanges `A` and `B`, and `χ(g) = 1` if it preserves both. Then `χ` is a homomorphism, `(θ,χ)` is injective, and each `g ≠ 1` that fixes a point of `S` has `θ(g) ≠ 1`, and `χ(g) = -1` if `θ(g)` is a reflection of the `n`-gon.

**Hand proof.** The marked polygon is a 2-face of a 4-polytope, so exactly two facets `A`, `B` contain it, and each `s(g)` preserves or exchanges them. So `χ` is a homomorphism. If `θ(g) = 1` and `χ(g) = 1`, then `s(g)` preserves a vertex and an edge of the polygon, the polygon and `A`, so it preserves a complete flag, and `g = 1` by Lemma 4.1. So `(θ,χ)` is injective.
Let `g ≠ 1` fix `y`, and suppose that `θ(g) = 1`, or that `θ(g)` is a reflection of the `n`-gon and `χ(g) = 1`. Then `θ(g²) = 1` and `χ(g²) = 1`, so `g² = 1`. By Lemma 8.5 for the group `{1, s(g)}` some realization `w` in the class `Θ⁻¹(y)` has `s(g)` acting by changes of signs of the coordinates. This linear map `R` fixes the centre of mass of the vertices of each face that `s(g)` preserves.
If `θ(g) = 1`, take a vertex of the polygon, an edge at this vertex, the polygon and `P`. If `θ(g)` is a reflection and `χ(g) = 1`, take a vertex or an edge of the polygon that `s(g)` preserves (a reflection of the names fixes a name or exchanges two neighbours), the polygon, `A` and `P`. In both cases these are four faces, each properly contained in the next one. A form of a face is 0 at the centres of the smaller faces and positive at the centre of the next one, so the four centres are affinely independent.
Hence `R` fixes a hyperplane of `ℝ^4`. Since `R ≠ 1`, it is a reflection in a coordinate hyperplane, and it takes the set of the vertices of `w` onto itself. The component of the class of `w` is compact, because `𝓜(P)` is. By `mirror_compact_four` `P` has at most nine vertices, a contradiction.

**Fidelity.** SAME as Corollary 8.15. That `G` is finite follows from the isomorphism with `Aut(P)`, so it is not a hypothesis; the group acts by maps of the set `S`, and their continuity follows from `heq`. Nothing is assumed on how `p(y)` depends on `y`, as in the print. The last printed sentence, that an automorphism other than `1` that fixes a class moves some vertex of the marked polygon, is the clause `th g ≠ 1`, because `e` is injective and `n ≥ 3`; it has no clause of its own. `Dih(n)` is the dihedral group of Mathlib; `dact` is its action on `ℤ/n`: `r i` is `k ↦ k + i`, and `sr i` is `k ↦ -k - i`; the elements `sr i` are the reflections of the `n`-gon.
`IsPolygon n F` says that the points `F k` are the vertices of a convex polygon and that each set `{k, k+1}` is an edge. The print and the theorem state a necessary condition only. -/
theorem kept_polygon {G : Type} [Group G] {S : Type} [TopologicalSpace S] [CompactSpace S] [MulAction G S] {n : ℕ} (hn : 3 ≤ n) (th : G →* DihedralGroup n)
    (p : S → ZMod n → Fin 2 → ℝ) (hF : ∀ y, IsPolygon n (p y)) {V : Type} [Fintype V] (v : V → Fin 4 → ℝ) (hv : NamelessShapes.Challenge.IsPolytope v) (hV : 9 < Fintype.card V)
    (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (heq : ∀ (g : G) (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w))
    (e : ZMod n → V) (hth : ∀ g k, (s g : Equiv.Perm V) (e k) = e (dact n (th g) k)) (hm : ∀ w : Realization v, IsMarkedFace (p (Θ (cls w))) w.1 e) :
    ∃ χ : G →* ℤˣ,
      (∃ A B, A ≠ B ∧ (∀ F, (NamelessShapes.Challenge.IsFacet v F ∧ Set.range e ⊆ F) ↔ (F = A ∨ F = B)) ∧
        ∀ g, (χ g = 1 ∧ (s g : Equiv.Perm V) '' A = A ∧ (s g : Equiv.Perm V) '' B = B) ∨ (χ g = -1 ∧ (s g : Equiv.Perm V) '' A = B ∧ (s g : Equiv.Perm V) '' B = A)) ∧
      Function.Injective (fun g => (th g, χ g)) ∧
      ∀ g, g ≠ 1 → ∀ y : S, g • y = y → th g ≠ 1 ∧ ∀ i, th g = .sr i → χ g = -1 := by
  have h0 : FaceAs (p (Θ (cl (base hv)))) v e := hm (base hv)
  have gF := hF (Θ (cl (base hv)))
  obtain ⟨A, B, hR⟩ := mark_ridge hv gF h0
  let j : G →* Equiv.Perm V := (combAut v).subtype.comp s.toMonoidHom
  have jth : ∀ g k, j g (e k) = e (dact n (th g) k) := hth
  have jc : ∀ g, IsCombIso v v (j g) := fun g => (s g).2
  have ji : ∀ g, j g = 1 → g = 1 := fun g h => s.map_eq_one_iff.1 (Subtype.ext h)
  have jR : ∀ g, j g '' Set.range e = Set.range e := fun g => by
    rw [← Set.range_comp]
    ext a
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨_, (jth g k).symm⟩
    · rintro ⟨k, rfl⟩; exact ⟨(dact n (th g)).symm k, by rw [Function.comp_apply, jth, Equiv.apply_symm_apply]⟩
  let j' : G →* Stab v (Set.range e) := j.codRestrict _ fun g => ⟨jc g, jR g⟩
  let ch : G →* ℤˣ := (side hR).comp j'
  have sp : ∀ g, (ch g = 1 ∧ j g '' A = A ∧ j g '' B = B) ∨ (ch g = -1 ∧ j g '' A = B ∧ j g '' B = A) := fun g => side_spec hR (j' g)
  have key : ∀ g, th g = 1 → ch g = 1 → g = 1 := fun g t c => ji g (ridge_fix hv hR (jc g) (by rintro _ ⟨k, rfl⟩; rw [jth, t, map_one, Equiv.Perm.one_apply]) (by
    rcases sp g with q | q
    · exact q.2.1
    · rw [c] at q; exact absurd q.1 (by decide)))
  refine ⟨ch, ⟨A, B, hR.2.1, hR.2.2, sp⟩, (injective_iff_map_eq_one (th.prod ch)).2 fun g h => key g (congrArg Prod.fst h) (congrArg Prod.snd h), fun g g1 y gy => ?_⟩
  obtain ⟨w, hw⟩ := cl_surj (Θ.symm y)
  have hy : Θ (cl w) = y := by rw [hw, Θ.apply_symm_apply]
  have hr : Θ (cl (PT4.Cor.rn (s g) w)) = Θ (cl w) :=
    (heq g w (PT4.Cor.rn (s g) w) fun a => PT4.Cor.rn_apply (s g) w a).trans ((congrArg (g • ·) hy).trans (gy.trans hy.symm))
  have hs : IsProjIso w.1 w.1 (j g) := fixed_proj (s g) w (Θ.injective hr)
  have hc : IsCompact (connectedComponent (cl w)) := by
    have : CompactSpace (Cls v) := Θ.symm.compactSpace
    exact isClosed_connectedComponent.isCompact
  have j1 : j g ≠ 1 := fun q => g1 (ji g q)
  refine ⟨fun t => fixed_names hv hV hn gF h0 j1 (jc g) (fun k => by rw [jth, t, map_one, Equiv.Perm.one_apply]) w hs hc, fun i ti => ?_⟩
  rcases sp g with q | q
  · refine absurd hc (reflected_names hv hV hn gF h0 hR j1 ?_ i (fun k => by rw [jth, ti, dact_sr]) (jR g) q.2.1 w hs)
    rw [← map_mul, key (g * g) (by rw [map_mul, ti, DihedralGroup.sr_mul_self]) (by rw [map_mul, q.1, one_mul]), map_one]
  · exact q.1


end NamelessShapes.KeptPolygon
