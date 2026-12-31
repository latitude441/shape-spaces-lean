/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.Statements
public import NamelessShapes.Triangulation

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Theorem A of the paper on shape spaces, with part (iv) proved without a hypothesis

=== HAND PROOF
Parts (i), (ii) and (iii) are the proved parts of `NamelessShapes.thm_C`. Part (iv) is proved there from the triangulation theorem of Łojasiewicz as a hypothesis. Here the hypothesis is replaced by `NamelessShapes.Triangulation.triangulation`.

1. A bounded semialgebraic set B that is open in its closure is homeomorphic to |K| - |L| for a complex K and a subcomplex L (`bounded_complex`). Take the triangulation τ : |K| → cl B of Theorem 6.1. Let D be the set of the x in |K| with τ(x) not in B. Write B as the intersection of cl B with an open set U. Then D is the preimage of the complement of U, so D is closed. D is a union of open simplices. Let L be the set of the F in K whose open simplex is contained in D. If F is in L and x is a point of |K| with support in F, then x is a limit of points of the open simplex of F: take (1 - t)x + tc, where c is the barycentre of F and t goes to 0. So x is in D. Hence each non-empty subset of F is in L, and L is a complex. A point x of |K| is in |L| if and only if it is in D. So τ maps |K| - |L| onto B.

2. Part (iv). Let X be homeomorphic to the shape space without names of a polytope. By (iii) this space is homeomorphic to a bounded semialgebraic set that is open in its closure. By step 1, X is homeomorphic to some |K| - |L|. Conversely, let X be non-empty and homeomorphic to |K| - |L|. Then |K| ≠ |L|. By (ii), with n the number of the vertices of K and d = n + 4, the set |K| - |L| is homeomorphic to the shape space without names of a d-polytope.

=== STATEMENTS
* theorem_A_full : the printed Theorem A, all four parts, with no hypothesis. The proposition `Theorem_A_full` is the proposition `Theorem_A` of `Challenge.lean`.
  Reader verdict: SAME as the printed Theorem A, all four parts; part (iii) also holds for d = 0. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* bounded_complex : step 1.
  Reader verdict: a step of the proof; it is WEAKER than Theorem A (iv), because it does not speak of shape spaces and has no converse. The paper does not state it alone
Differences between the statement and the paper: (1) A complex is an abstract complex on a finite vertex set ι, and |K| is a subset of ℝ^ι. The empty complex is allowed; its space is empty. (2) In part (iv) the space X is a non-empty type with a topology. (3) A polytope is the family of its vertices with a finite index set.
-/

open Set Topology

namespace NamelessShapes.Triangulation

open NamelessShapes.Challenge
open PT4.G (Cls0)
open PT4.Sa (SemiAlg)

/-- a bounded semialgebraic set that is open in its closure is a finite complex without a subcomplex -/
theorem bounded_complex {ν : Type} [Finite ν] {B : Set (ν → ℝ)} (h1 : Bornology.IsBounded B) (h2 : SemiAlg B) (h3 : ∃ U, IsOpen U ∧ B = _root_.closure B ∩ U) :
    ∃ (ι : Type) (_ : Fintype ι) (K L : Set (Finset ι)), PT4.Cor.Cx K ∧ PT4.Cor.Cx L ∧ L ⊆ K ∧ Nonempty (B ≃ₜ (PT4.Cor.Sp K \ PT4.Cor.Sp L : Set (ι → ℝ))) := by
  classical
  obtain ⟨ι, fι, K, τ, hK, hsim⟩ : ∃ (ι : Type) (_ : Fintype ι) (K : Set (Finset ι)) (τ : PT4.Cor.Sp K ≃ₜ _root_.closure B), PT4.Cor.Cx K ∧
      ∀ F ∈ K, (∀ x : PT4.Cor.Sp K, (∀ i, i ∈ F ↔ x.1 i ≠ 0) → (τ x : ν → ℝ) ∈ B) ∨ ∀ x : PT4.Cor.Sp K, (∀ i, i ∈ F ↔ x.1 i ≠ 0) → (τ x : ν → ℝ) ∉ B := triangulation h1 (PT4.Cor.saReal h2)
  have hτ : ∀ x y : PT4.Cor.Sp K, (∀ i, x.1 i ≠ 0 ↔ y.1 i ≠ 0) → ((τ x : ν → ℝ) ∈ B ↔ (τ y : ν → ℝ) ∈ B) := fun x y h => by
    obtain ⟨-, -, F, hF, h2⟩ := x.2
    rcases hsim F hF with k | k
    · exact ⟨fun _ => k y fun i => (h2 i).trans (h i), fun _ => k x h2⟩
    · exact ⟨fun c => (k x h2 c).elim, fun c => (k y (fun i => (h2 i).trans (h i)) c).elim⟩
  obtain ⟨U, hU, hB⟩ := h3
  -- D: the preimage of the closure without B; it is closed
  let D : Set (PT4.Cor.Sp K) := {x | (τ x : ν → ℝ) ∉ B}
  have hD : ∀ x, x ∈ D ↔ (τ x : ν → ℝ) ∈ Uᶜ := fun x => by
    show _ ∉ B ↔ _ ∉ U
    refine not_congr ⟨fun h => (hB ▸ h : _ ∈ _root_.closure B ∩ U).2, fun h => ?_⟩
    exact (Set.ext_iff.1 hB _).2 ⟨(τ x).2, h⟩
  have cD : IsClosed D := by
    have : D = (fun x => (τ x : ν → ℝ)) ⁻¹' Uᶜ := Set.ext hD
    rw [this]; exact hU.isClosed_compl.preimage (continuous_subtype_val.comp τ.continuous)
  -- L: the open simplices in D
  let L : Set (Finset ι) := {F | F ∈ K ∧ ∀ x : PT4.Cor.Sp K, (∀ i, i ∈ F ↔ x.1 i ≠ 0) → x ∈ D}
  -- a closed union of open simplices contains the faces of each of them
  have face : ∀ F ∈ L, ∀ x : PT4.Cor.Sp K, (∀ i, x.1 i ≠ 0 → i ∈ F) → x ∈ D := fun F hF x hx => by
    have cF : (0 : ℝ) < F.card := by exact_mod_cast (hK F hF.1).1.card_pos
    let c : ι → ℝ := fun i => if i ∈ F then (F.card : ℝ)⁻¹ else 0
    have c1 : ∑ i, c i = 1 := by
      show ∑ i, ite _ _ _ = _
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ cF.ne']
    let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have t0 : ∀ n, 0 < t n := fun n => Nat.one_div_pos_of_nat
    have t1 : ∀ n, t n ≤ 1 := fun n => by show 1 / ((n : ℝ) + 1) ≤ 1; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    let z : ℕ → ι → ℝ := fun n i => (1 - t n) * x.1 i + t n * c i
    have zF : ∀ n i, i ∈ F ↔ z n i ≠ 0 := fun n i => by
      constructor
      · intro hi
        have : 0 < c i := by show 0 < ite _ _ _; rw [ite_eq_left hi]; exact inv_pos.2 cF
        exact (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [t1 n]) (x.2.1 i)) (mul_pos (t0 n) this)).ne'
      · intro k
        by_contra hi
        have a : x.1 i = 0 := by by_contra h; exact hi (hx i h)
        have b : c i = 0 := ite_eq_right hi
        exact k (by show (1 - t n) * x.1 i + t n * c i = 0; rw [a, b]; ring)
    have c0 : ∀ i, 0 ≤ c i := fun i => by show 0 ≤ ite _ _ _; split_ifs; exacts [(inv_pos.2 cF).le, le_rfl]
    have zs : ∀ n, z n ∈ PT4.Cor.Sp K := fun n => ⟨fun i => add_nonneg (mul_nonneg (by linarith [t1 n]) (x.2.1 i)) (mul_nonneg (t0 n).le (c0 i)), by
      show ∑ i, ((1 - t n) * x.1 i + t n * c i) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, x.2.2.1, c1]; ring, F, hF.1, zF n⟩
    have lim : Filter.Tendsto (fun n => (⟨z n, zs n⟩ : PT4.Cor.Sp K)) Filter.atTop (𝓝 x) := by
      rw [tendsto_subtype_rng]
      refine tendsto_pi_nhds.2 fun i => ?_
      have ht : Filter.Tendsto t Filter.atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul_const (x.1 i) |>.add (ht.mul_const (c i))
      simpa using this
    exact cD.mem_of_tendsto lim (Filter.Eventually.of_forall fun n => hF.2 _ (zF n))
  have hL : PT4.Cor.Cx L := fun F hF => ⟨(hK F hF.1).1, fun F' h h' => ⟨(hK F hF.1).2 F' h h', fun x hx => face F hF x fun i hi => h ((hx i).2 hi)⟩⟩
  -- |L| = D
  have mem : ∀ x : PT4.Cor.Sp K, x.1 ∈ PT4.Cor.Sp L ↔ x ∈ D := fun x => by
    obtain ⟨h0, h1, F, hF, h⟩ := x.2
    constructor
    · rintro ⟨-, -, F', hF', h'⟩
      exact hF'.2 x h'
    · intro k
      exact ⟨h0, h1, F, ⟨hF, fun y hy => fun hB => k ((hτ x y fun i => (h i).symm.trans (hy i)).2 hB)⟩, h⟩
  -- the restriction of the triangulation
  refine ⟨ι, fι, K, L, hK, hL, fun F hF => hF.1, ⟨?_⟩⟩
  let b : B → _root_.closure B := fun y => ⟨y.1, subset_closure y.2⟩
  have cb : Continuous b := continuous_subtype_val.subtype_mk _
  let a : (PT4.Cor.Sp K \ PT4.Cor.Sp L : Set (ι → ℝ)) → PT4.Cor.Sp K := fun x => ⟨x.1, x.2.1⟩
  have ca : Continuous a := continuous_subtype_val.subtype_mk _
  have hb : ∀ y, (τ.symm (b y)).1 ∈ PT4.Cor.Sp K \ PT4.Cor.Sp L := fun y => ⟨(τ.symm (b y)).2, fun k => by
    have h : (τ (τ.symm (b y)) : ν → ℝ) ∉ B := (mem _).1 k
    rw [τ.apply_symm_apply] at h
    exact h y.2⟩
  have ha : ∀ x, (τ (a x) : ν → ℝ) ∈ B := fun x => by by_contra k; exact x.2.2 ((mem (a x)).2 k)
  exact
    { toFun := fun y => ⟨(τ.symm (b y)).1, hb y⟩
      invFun := fun x => ⟨(τ (a x)).1, ha x⟩
      left_inv := fun y => Subtype.ext (by show (τ (τ.symm (b y))).1 = (b y).1; rw [τ.apply_symm_apply])
      right_inv := fun x => Subtype.ext (by show (τ.symm (τ (a x))).1 = (a x).1; rw [τ.symm_apply_apply])
      continuous_toFun := (continuous_subtype_val.comp (τ.symm.continuous.comp cb)).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp (τ.continuous.comp ca)).subtype_mk _ }

open MvPolynomial in
/-- **Theorem A** without a hypothesis. (i) Let `X ⊆ ℝ^n` be a non-empty set that is given by finitely many equations `f = 0`, finitely many inequalities `h > 0` and `k` inequalities
`g_j ≥ 0`, for polynomials with rational coefficients. For each `d ≥ max(4, k + 1)` and each `N` there is a `d`-polytope with more than `N` vertices whose shape
space without names is homeomorphic to `X`.
(ii) Let `K` be a complex of dimension at most `n` and `L` a subcomplex with `|K| ≠ |L|`. For each `d ≥ max(4, n + 1)` and each `N` there is a `d`-polytope with more than
`N` vertices whose shape space without names is homeomorphic to `|K| - |L|`.
(iii) For each polytope the shape space without names is locally compact, and it is homeomorphic to a bounded semialgebraic set over `ℚ` that is open in its closure.
(iv) A non-empty topological space is homeomorphic to the shape space without names of some polytope if and only if it is homeomorphic to `|K| - |L|` for a complex `K` and a subcomplex `L`. -/
def Theorem_A_full : Prop :=
  (∀ (n k : ℕ) (E P : Finset (MvPolynomial (Fin n) ℚ)) (g : Fin k → MvPolynomial (Fin n) ℚ) (X : Set (Fin n → ℝ)),
    X = {x | (∀ f ∈ E, aeval x f = 0) ∧ (∀ j, 0 ≤ aeval x (g j)) ∧ ∀ h ∈ P, 0 < aeval x h} → X.Nonempty →
      ∀ d, max 4 (k + 1) ≤ d → ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ),
        N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ X)) ∧
  (∀ (n : ℕ) (ι : Type) [Fintype ι] (K L : Set (Finset ι)), IsComplex K → IsComplex L → L ⊆ K → (∀ F ∈ K, F.card ≤ n + 1) → space K ≠ space L →
      ∀ d, max 4 (n + 1) ≤ d → ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ),
        N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ (space K \ space L : Set (ι → ℝ)))) ∧
  (∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → LocallyCompactSpace (ShapeSpace₀ v) ∧
      ∃ (κ : Type) (_ : Finite κ) (T : Set (κ → ℝ)), IsSemialgebraic T ∧ Bornology.IsBounded T ∧ (∃ U, IsOpen U ∧ T = closure T ∩ U) ∧
        Nonempty (ShapeSpace₀ v ≃ₜ T)) ∧
  (∀ (X : Type) [TopologicalSpace X] [Nonempty X],
      (∃ (d : ℕ) (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), IsPolytope v ∧ Nonempty (X ≃ₜ ShapeSpace₀ v)) ↔
        ∃ (ι : Type) (_ : Fintype ι) (K L : Set (Finset ι)), IsComplex K ∧ IsComplex L ∧ L ⊆ K ∧ Nonempty (X ≃ₜ (space K \ space L : Set (ι → ℝ))))

/-- **Theorem A**, without a hypothesis. -/
theorem theorem_A_full : Theorem_A_full := by
  have three := NamelessShapes.thm_C.2.2.1
  refine ⟨NamelessShapes.thm_C.1, NamelessShapes.thm_C.2.1, three, fun X _ _ => ⟨?_, ?_⟩⟩
  · rintro ⟨d, V, fV, v, hv, ⟨H⟩⟩
    obtain ⟨-, κ, _, T, a, b, c, ⟨H1⟩⟩ := three d V v hv
    obtain ⟨ι, fι, K, L, h1, h2, h3, ⟨H2⟩⟩ := bounded_complex b a c
    exact ⟨ι, fι, K, L, h1, h2, h3, ⟨(H.trans H1).trans H2⟩⟩
  · rintro ⟨ι, fι, K, L, h1, h2, h3, ⟨H⟩⟩
    obtain ⟨x⟩ := ‹Nonempty X›
    have ne : space K ≠ space L := fun h => (H x).2.2 (h.subset (H x).2.1)
    obtain ⟨V, fV, v, -, hv, ⟨H'⟩⟩ := NamelessShapes.thm_C.2.1 (Fintype.card ι) ι K L h1 h2 h3 (fun F _ => (Finset.card_le_univ F).trans (Nat.le_succ _)) ne
      (Fintype.card ι + 4) (by omega) 0
    exact ⟨_, V, fV, v, hv, ⟨H.trans H'.symm⟩⟩

end NamelessShapes.Triangulation
