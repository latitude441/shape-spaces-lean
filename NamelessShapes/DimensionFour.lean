/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.Solution

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let 𝒦 be a complex and ℒ a subcomplex with |𝒦| ≠ |ℒ|, and suppose that each member of 𝒦 outside ℒ has at most 4 elements. Let 𝒦' be the set of the non-empty subsets of the members of 𝒦 outside ℒ, and ℒ' = 𝒦' ∩ ℒ.
Both are complexes, and each member of 𝒦' has at most 4 elements. If x is in |𝒦| - |ℒ|, then its support F is in 𝒦 and not in ℒ. So F is in 𝒦', and x is in |𝒦'|; it is not in |ℒ'|, because F is not in ℒ. Conversely let x be in
|𝒦'| - |ℒ'| with the support F. Then F is in 𝒦' ⊆ 𝒦 and not in ℒ, so x is in |𝒦| - |ℒ|. So the two differences are one set. It is not empty, so |𝒦'| ≠ |ℒ'|. Theorem A(ii) for 𝒦', ℒ', n = 3 and d = 4 = max(4, n + 1) gives the polytopes.

Now let X be a space that is homeomorphic to |𝒦| - |ℒ| and contains no subspace homeomorphic to ℝ⁴. Suppose that a member F of 𝒦 outside ℒ has at least 5 elements. Let i_0, …, i_4 be five of them. For y in ℝ⁴ let w_i = exp(y_k) for i = i_k, k < 4,
w_i = 1 for the other i in F, and w_i = 0 for i outside F. The point w / Σ w_i has the support F, so it is in |𝒦| - |ℒ|. It depends continuously on y, and y_k = log(x_(i_k) / x_(i_4)) gives y back continuously. So ℝ⁴ is embedded in X, a contradiction.
So each member of 𝒦 outside ℒ has at most 4 elements, and the first part applies.

=== FIDELITY
Printed (after Theorem A): "If dim K <= 3, the polytope in (ii) can be taken of dimension 4."
Printed (Theorem A(ii)): "Let 𝒦 be a complex of dimension at most n and ℒ a subcomplex with |𝒦| ≠ |ℒ|. For each d ≥ max(4, n+1) and each N there is a d-polytope P with more than N vertices such that ℳ₀(P) is homeomorphic to |𝒦| - |ℒ|."
Lean: `dimension_four` : let 𝒦 be a complex on a finite set and ℒ a subcomplex with |𝒦| ≠ |ℒ|, such that each member of 𝒦 that is not in ℒ has at most 4 elements. For each N there is a 4-polytope with more than N vertices whose shape space without names is homeomorphic to
|𝒦| - |ℒ|. The dimension of the space is read here from the open simplices of which the space |𝒦| - |ℒ| consists; 𝒦 itself can have a larger dimension if its larger simplices are in ℒ. The case dim 𝒦 ≤ 3 is contained (`dimension_four_complex`).
`dimension_four_space` : the same for each non-empty topological space X that is homeomorphic to some |𝒦| - |ℒ| and in which ℝ⁴ has no embedding. This hypothesis follows from "X has dimension at most 3" for each notion of dimension that does not grow for subspaces and gives 4 for ℝ⁴; Lean
does not state this last sentence, because Mathlib has no such dimension.
`dimension_four_shape` : if the shape space without names of some polytope of some dimension contains no embedded ℝ⁴, then it is the shape space without names of a 4-polytope with more than N vertices, for each N. This is a consequence with Theorem A(iv); the paper does not print it.
The next printed sentence, "We do not know whether dimension 4 is enough for all spaces", is a question and has no Lean statement.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `dimension_four_complex` SAME. `dimension_four` STRONGER: only the simplices outside ℒ need dimension at most 3. `dimension_four_space` DIFFERENT: its hypothesis is that ℝ⁴ has no embedding in X, and the paper does not print this form. That this is equivalent to "dimension at most 3" for these spaces is not in the Lean statement.
`dimension_four_shape` DIFFERENT: no printed sentence says it, and it covers no printed claim.
-/

namespace NamelessShapes.Remarks

open NamelessShapes.Challenge Topology

section

variable {ι : Type}

/-- The non-empty subsets of the members of `K` that are not in `L`. -/
def hull (K L : Set (Finset ι)) : Set (Finset ι) := {F | F.Nonempty ∧ ∃ F' ∈ K, F' ∉ L ∧ F ⊆ F'}

theorem hull_complex (K L : Set (Finset ι)) : IsComplex (hull K L) :=
  fun _ ⟨h, F', a, b, c⟩ => ⟨h, fun _ s n => ⟨n, F', a, b, s.trans c⟩⟩

theorem hull_subset {K : Set (Finset ι)} (L : Set (Finset ι)) (hK : IsComplex K) : hull K L ⊆ K := fun _ ⟨h, F', a, _, c⟩ => (hK F' a).2 _ c h

variable [Fintype ι]

omit [Fintype ι] in
theorem support_unique {x : ι → ℝ} {F F' : Finset ι} (h : ∀ i, i ∈ F ↔ x i ≠ 0) (h' : ∀ i, i ∈ F' ↔ x i ≠ 0) : F = F' :=
  Finset.ext fun i => (h i).trans (h' i).symm

/-- `|K| - |L|` does not change if we take the subcomplex of `K` that is given by the members outside `L`. -/
theorem hull_space {K L : Set (Finset ι)} (hK : IsComplex K) : space K \ space L = space (hull K L) \ space (hull K L ∩ L) := by
  ext x
  constructor
  · rintro ⟨⟨h0, h1, F, hF, s⟩, n⟩
    have FL : F ∉ L := fun h => n ⟨h0, h1, F, h, s⟩
    refine ⟨⟨h0, h1, F, ⟨(hK F hF).1, F, hF, FL, subset_rfl⟩, s⟩, ?_⟩
    rintro ⟨-, -, F', h', s'⟩
    exact FL (support_unique s s' ▸ h'.2)
  · rintro ⟨⟨h0, h1, F, hF, s⟩, n⟩
    refine ⟨⟨h0, h1, F, hull_subset L hK hF, s⟩, ?_⟩
    rintro ⟨-, -, F', h', s'⟩
    exact n ⟨h0, h1, F, ⟨hF, support_unique s s' ▸ h'⟩, s⟩

/-- **After Theorem A.** For a space `|K| - |L|` of dimension at most `3` the polytopes in (ii) can be taken in dimension `4`. The dimension is that of the open simplices of `K` that are not in `L`. -/
theorem dimension_four (K L : Set (Finset ι)) (hK : IsComplex K) (hL : IsComplex L) (hLK : L ⊆ K) (hne : space K ≠ space L) (h3 : ∀ F ∈ K, F ∉ L → F.card ≤ 4) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ (space K \ space L : Set (ι → ℝ))) := by
  have ne : space (hull K L) ≠ space (hull K L ∩ L) := by
    intro h
    have e := hull_space (L := L) hK
    rw [h, Set.sdiff_self, Set.sdiff_eq_empty] at e
    exact hne (e.antisymm fun x ⟨a, b, F, hF, c⟩ => ⟨a, b, F, hLK hF, c⟩)
  rw [hull_space hK]
  exact NamelessShapes.Solution.theorem_A.2.1 3 ι (hull K L) (hull K L ∩ L) (hull_complex K L)
    (fun F hF => ⟨(hL F hF.2).1, fun F' s n => ⟨(hull_complex K L F hF.1).2 F' s n, (hL F hF.2).2 F' s n⟩⟩) Set.inter_subset_left
    (fun F ⟨_, F', a, b, c⟩ => (Finset.card_le_card c).trans (h3 F' a b)) ne 4 (by norm_num) N

/-- The case of a complex `K` of dimension at most `3`. -/
theorem dimension_four_complex (K L : Set (Finset ι)) (hK : IsComplex K) (hL : IsComplex L) (hLK : L ⊆ K) (hne : space K ≠ space L) (h3 : ∀ F ∈ K, F.card ≤ 3 + 1) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ (space K \ space L : Set (ι → ℝ))) :=
  dimension_four K L hK hL hLK hne (fun F h _ => h3 F h) N

/-- If a member of `K` outside `L` has at least `5` elements, then `ℝ⁴` has an embedding in `|K| - |L|`. -/
theorem embedded_four {K L : Set (Finset ι)} {F : Finset ι} (hF : F ∈ K) (hL : F ∉ L) (h5 : 5 ≤ F.card) :
    ∃ f : (Fin 4 → ℝ) → (space K \ space L : Set (ι → ℝ)), IsEmbedding f := by
  classical
  obtain ⟨t, tF, ht⟩ := Finset.exists_subset_card_eq h5
  let q : Fin 5 ≃ t := (t.equivFinOfCardEq ht).symm
  let e : Fin 5 → ι := fun k => (q k : ι)
  have eF : ∀ k, e k ∈ F := fun k => tF (q k).2
  have ei : Function.Injective e := fun a b h => q.injective (Subtype.ext h)
  -- the weights
  let w : (Fin 4 → ℝ) → ι → ℝ := fun y i => if i ∈ F then Real.exp (∑ k : Fin 4, if e k.castSucc = i then y k else 0) else 0
  have wc : ∀ i, Continuous fun y => w y i := fun i => by
    by_cases hi : i ∈ F
    · simp only [w, ite_eq_left hi]
      refine Real.continuous_exp.comp (continuous_finsetSum _ fun k _ => ?_)
      by_cases h : e k.castSucc = i
      · simp only [ite_eq_left h]; exact continuous_apply k
      · simp only [ite_eq_right h]; exact continuous_const
    · simp only [w, ite_eq_right hi]; exact continuous_const
  have w0 : ∀ y i, i ∈ F → 0 < w y i := fun y i hi => by simp only [w, ite_eq_left hi]; exact Real.exp_pos _
  have wn : ∀ y i, 0 ≤ w y i := fun y i => by
    by_cases hi : i ∈ F
    · exact (w0 y i hi).le
    · simp only [w, ite_eq_right hi]; exact le_rfl
  have wk : ∀ y (k : Fin 4), w y (e k.castSucc) = Real.exp (y k) := fun y k => by
    simp only [w, ite_eq_left (eF _)]
    congr 1
    rw [Finset.sum_eq_single k (fun j _ hj => ite_eq_right fun h => hj (Fin.castSucc_injective _ (ei h))) (fun h => absurd (Finset.mem_univ k) h), ite_eq_left rfl]
  have wl : ∀ y, w y (e (Fin.last 4)) = 1 := fun y => by
    simp only [w, ite_eq_left (eF _)]
    rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h => (Fin.castSucc_lt_last j).ne (ei h), Real.exp_zero]
  let s : (Fin 4 → ℝ) → ℝ := fun y => ∑ i, w y i
  have s0 : ∀ y, 0 < s y := fun y => lt_of_lt_of_le (w0 y _ (eF 0)) (Finset.single_le_sum (fun i _ => wn y i) (Finset.mem_univ _))
  have sc : Continuous s := continuous_finsetSum _ fun i _ => wc i
  let x : (Fin 4 → ℝ) → ι → ℝ := fun y i => w y i / s y
  have xc : Continuous x := continuous_pi fun i => (wc i).div sc fun y => (s0 y).ne'
  have xs : ∀ y i, i ∈ F ↔ x y i ≠ 0 := fun y i => by
    constructor
    · intro hi; exact (div_pos (w0 y i hi) (s0 y)).ne'
    · intro h
      by_contra hi
      exact h (by simp only [x, w, ite_eq_right hi, zero_div])
  have xm : ∀ y, x y ∈ space K \ space L := fun y => by
    refine ⟨⟨fun i => div_nonneg (wn y i) (s0 y).le, ?_, F, hF, xs y⟩, ?_⟩
    · simp only [x]; rw [← Finset.sum_div]; exact div_self (s0 y).ne'
    · rintro ⟨-, -, F', h', s'⟩
      exact hL (support_unique (xs y) s' ▸ h')
  -- the way back
  let P : Type := {z : ι → ℝ // ∀ i ∈ F, 0 < z i}
  let g : (Fin 4 → ℝ) → P := fun y => ⟨x y, fun i hi => div_pos (w0 y i hi) (s0 y)⟩
  let r : P → Fin 4 → ℝ := fun z k => Real.log (z.1 (e k.castSucc) / z.1 (e (Fin.last 4)))
  have rc : Continuous r := continuous_pi fun k => by
    refine Continuous.log (Continuous.div ((continuous_apply _).comp continuous_subtype_val) ((continuous_apply _).comp continuous_subtype_val) fun z => (z.2 _ (eF _)).ne') fun z => ?_
    exact (div_pos (z.2 _ (eF _)) (z.2 _ (eF _))).ne'
  have li : Function.LeftInverse r g := fun y => funext fun k => by
    show Real.log ((w y (e k.castSucc) / s y) / (w y (e (Fin.last 4)) / s y)) = y k
    rw [div_div_div_cancel_right₀ (s0 y).ne', wk, wl, div_one, Real.log_exp]
  have ge : IsEmbedding x := IsEmbedding.subtypeVal.comp (li.isEmbedding rc (xc.subtype_mk _))
  exact ⟨fun y => ⟨x y, xm y⟩, ge.codRestrict _ xm⟩

end

/-- **After Theorem A**, for a topological space: if `X` is not empty and homeomorphic to some `|K| - |L|`, and if `ℝ⁴` has no embedding in `X`, then `X` is the shape space without names of a `4`-polytope with more than `N` vertices, for each `N`. -/
theorem dimension_four_space (X : Type) [TopologicalSpace X] [Nonempty X] (hX : ∃ (ι : Type) (_ : Fintype ι) (K L : Set (Finset ι)), IsComplex K ∧ IsComplex L ∧ L ⊆ K ∧ Nonempty (X ≃ₜ (space K \ space L : Set (ι → ℝ))))
    (h3 : ∀ f : (Fin 4 → ℝ) → X, ¬ IsEmbedding f) (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ X) := by
  obtain ⟨ι, _, K, L, hK, hL, hLK, ⟨H⟩⟩ := hX
  have hne : space K ≠ space L := fun h => by
    have x := H (Classical.arbitrary X)
    exact x.2.2 ((Set.ext_iff.1 h _).1 x.2.1)
  obtain ⟨V, fV, v, a, b, ⟨T⟩⟩ := dimension_four K L hK hL hLK hne (fun F hF hn => by
    by_contra h
    obtain ⟨f, hf⟩ := embedded_four hF hn (by omega)
    exact h3 _ (H.symm.isEmbedding.comp hf)) N
  exact ⟨V, fV, v, a, b, ⟨T.trans H.symm⟩⟩

/-- A shape space without names, of a polytope of any dimension, in which `ℝ⁴` has no embedding is the shape space without names of a `4`-polytope with more than `N` vertices. -/
theorem dimension_four_shape {d : ℕ} {V : Type} [Fintype V] (v : V → Fin d → ℝ) (hv : IsPolytope v) (h3 : ∀ f : (Fin 4 → ℝ) → ShapeSpace₀ v, ¬ IsEmbedding f) (N : ℕ) :
    ∃ (V' : Type) (_ : Fintype V') (v' : V' → Fin 4 → ℝ), N < Fintype.card V' ∧ IsPolytope v' ∧ Nonempty (ShapeSpace₀ v' ≃ₜ ShapeSpace₀ v) :=
  have : Nonempty (ShapeSpace₀ v) := ⟨cls₀ ⟨v, hv, fun Z => by simp⟩⟩
  dimension_four_space _ ((NamelessShapes.Solution.theorem_A.2.2.2 _).1 ⟨d, V, inferInstance, v, hv, ⟨Homeomorph.refl _⟩⟩) h3 N

end NamelessShapes.Remarks
