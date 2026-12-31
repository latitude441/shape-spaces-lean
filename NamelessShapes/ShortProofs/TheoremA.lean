/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.ShortProofs.WeakSystems
public import NamelessShapes.ShortProofs.OrbitQuotient

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Theorem A of "Projective realization spaces of unlabeled polytopes and equivariant universality": quotients and shape spaces without names

=== HAND PROOF
Printed: Theorem A. (i) A non-empty set X that is given over ℚ by equations, strict inequalities and k weak inequalities is homeomorphic to the shape space without names of a d-polytope with more than N vertices, for each d ≥ max(4, k + 1) and each N. (ii) The same holds for |𝒦| - |ℒ| with a complex 𝒦 of dimension at most n and a subcomplex ℒ with |𝒦| ≠ |ℒ|, for each d ≥ max(4, n + 1). (iii) Each shape space without names is locally compact, and it is homeomorphic to a bounded semialgebraic set over ℚ that is open in its closure. (iv) A non-empty space is homeomorphic to a shape space without names if and only if it is homeomorphic to |𝒦| - |ℒ| for a complex 𝒦 and a subcomplex ℒ.

(i) Replace each g_i(x) ≥ 0 by z_i² = g_i(x). This gives a non-empty basic set S, and the group G = {1, -1}^k acts by the signs of the z_i. The orbits are the fibres of the projection S → X, and x ↦ [(x, √g_1(x), ..., √g_k(x))] is a continuous inverse of S/G → X. The matrices diag(q_1, ..., q_k, q_1⋯q_k, 1, ..., 1) represent G faithfully in O(d), because d ≥ k + 1. They have determinant 1, so none is a reflection. The theorem on prescribed groups, with no marked face, gives a d-polytope P with more than N vertices such that the shape space with names is equivariantly homeomorphic to S. The shape space without names is the quotient by Aut(P). So it is homeomorphic to S/G and to X.

(ii) |𝒦| - |ℒ| is the solution set of these conditions: σ_1 = 1; Π_(i in F) x_i = 0 for each non-empty F outside 𝒦; σ_m ≥ 0 for 2 ≤ m ≤ n + 1; the sum of the Π_(i in F) x_i² over F in 𝒦 but not in ℒ is positive. Here σ_m are the elementary symmetric functions. The equations put the support of x into 𝒦, so all higher σ_m are zero. Then Π (t + x_i) has no positive zero, and all x_i ≥ 0. There are n weak inequalities, and (i) applies.

(iii) The shape space with names is homeomorphic to a closed basic set Ŝ on which the finite group A = Aut(P) permutes the coordinates. For y in Ŝ let q(y) be the list of the coefficients of Π_α (t - Σ u_i (αy)_i). By unique factorization q(y) determines the orbit of y. The sums of the squares of the coordinates over the orbit are polynomials in q(y). So q is a closed map, and it induces a homeomorphism from Ŝ/A to a closed semialgebraic set. The map x ↦ x / √(1 + |x|²) takes this set to a set B that is closed in the open unit ball. So B is bounded, locally compact and open in its closure.

(iv) Let B be the set in (iii). By the triangulation theorem of Łojasiewicz (S. Łojasiewicz, Triangulation of semi-analytic sets, 1964, Theorem 3, p. 464) there are a complex 𝒦 and a homeomorphism from |𝒦| to the closure of B that takes each open simplex into B or into the complement of B. The preimage of the points outside B is a union of open simplices. It is closed, because B is open in its closure. So with an open simplex it contains all faces, and it is |ℒ| for a subcomplex ℒ. The restriction of the homeomorphism gives the claim. The other direction is (ii).

=== STATEMENTS
* thm_C_short : the printed Theorem A, with its four parts in the printed order. `Cls0 v` is the space of the realizations of the polytope v modulo all projective maps, without names. `Cx`, `Sp` are complexes and their spaces. The `example` compares the statement with that of the library theorem `PL.N1.thm_C`: they are the same.
* complex_model : the first half of the proof of (iv).
The triangulation theorem of Łojasiewicz is a published theorem. In this file it enters as the hypothesis `Lojasiewicz` of part (iv) only. The file `Triangulation.lean` proves the printed Theorem 6.1, and `TheoremAWithoutHypothesis.lean` proves part (iv) from it, with no hypothesis. The printed proof uses the same theorem in the same place, and the paper says so after the theorem. Parts (i), (ii) and (iii) have no hypothesis of this kind.
Differences: (1) `Lojasiewicz` is stated for a set that is semialgebraic over ℝ, as in the source. (2) The text treats the point, as the shape space of a polytope of dimension 0, in (iv) also; the printed theorem has dimension d ≥ 1 in (iii), and Lean has each d in (iii) and (iv), also d = 0.
The proof uses these earlier theorems from the library: the theorem on prescribed groups and marked faces, the homeomorphism between the quotient by Aut(P) and the shape space without names, the description with slack matrices, and the equivariant closed model.

Reader verdict (each Lean statement was compared with the printed text, without the proofs): `thm_C_short` SAME in the parts (i), (ii) and (iii), WEAKER in part (iv), where the triangulation theorem is a hypothesis. `theorem_A_full` has part (iv) without it.
-/

open Module PT4.G Set Topology
open PU6 (IsPolytope IsCombIso IsProjIso)
open PT4.Sa (SemiAlg)

namespace Short4.A

/-- a bounded semialgebraic set that is open in its closure is a finite complex without a subcomplex -/
theorem complex_model (L3 : PT4.Cor.Lojasiewicz) {ν : Type} [Finite ν] {B : Set (ν → ℝ)} (h1 : Bornology.IsBounded B) (h2 : SemiAlg B) (h3 : ∃ U, IsOpen U ∧ B = _root_.closure B ∩ U) :
    ∃ (ι : Type) (_ : Fintype ι) (K L : Set (Finset ι)), PT4.Cor.Cx K ∧ PT4.Cor.Cx L ∧ L ⊆ K ∧ Nonempty (B ≃ₜ (PT4.Cor.Sp K \ PT4.Cor.Sp L : Set (ι → ℝ))) := by
  classical
  obtain ⟨ι, fι, K, τ, hK, hτ⟩ := PT4.Cor.triangulate L3 h1 h2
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
        have : 0 < c i := by show 0 < ite _ _ _; rw [if_pos hi]; exact inv_pos.2 cF
        exact (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [t1 n]) (x.2.1 i)) (mul_pos (t0 n) this)).ne'
      · intro k
        by_contra hi
        have a : x.1 i = 0 := by by_contra h; exact hi (hx i h)
        have b : c i = 0 := if_neg hi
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

/-- **Theorem A, parts (i) to (iv).** -/
theorem thm_C_short :
    (∀ (n k : ℕ) (E P : Finset (MvPolynomial (Fin n) ℚ)) (g : Fin k → MvPolynomial (Fin n) ℚ) (X : Set (Fin n → ℝ)),
      X = {x | (∀ f ∈ E, MvPolynomial.aeval x f = 0) ∧ (∀ j, 0 ≤ MvPolynomial.aeval x (g j)) ∧ ∀ h ∈ P, 0 < MvPolynomial.aeval x h} → X.Nonempty →
      ∀ d, max 4 (k + 1) ≤ d → ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (Cls0 v ≃ₜ X)) ∧
    (∀ (n : ℕ) (ι : Type) [Fintype ι] (K L : Set (Finset ι)), PT4.Cor.Cx K → PT4.Cor.Cx L → L ⊆ K → (∀ F ∈ K, F.card ≤ n + 1) → PT4.Cor.Sp K ≠ PT4.Cor.Sp L →
      ∀ d, max 4 (n + 1) ≤ d → ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (Cls0 v ≃ₜ (PT4.Cor.Sp K \ PT4.Cor.Sp L : Set (ι → ℝ)))) ∧
    (∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → LocallyCompactSpace (Cls0 v) ∧
      ∃ (κ : Type) (_ : Finite κ) (T : Set (κ → ℝ)), PT4.Sa.SemiAlg T ∧ Bornology.IsBounded T ∧ (∃ U, IsOpen U ∧ T = _root_.closure T ∩ U) ∧ Nonempty (Cls0 v ≃ₜ T)) ∧
    (PT4.Cor.Lojasiewicz → ∀ (X : Type) [TopologicalSpace X] [Nonempty X], (∃ (d : ℕ) (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), IsPolytope v ∧ Nonempty (X ≃ₜ Cls0 v)) ↔
      ∃ (ι : Type) (_ : Fintype ι) (K L : Set (Finset ι)), PT4.Cor.Cx K ∧ PT4.Cor.Cx L ∧ L ⊆ K ∧ Nonempty (X ≃ₜ (PT4.Cor.Sp K \ PT4.Cor.Sp L : Set (ι → ℝ)))) := by
  -- (iii)
  have three : ∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → LocallyCompactSpace (Cls0 v) ∧
      ∃ (κ : Type) (_ : Finite κ) (T : Set (κ → ℝ)), PT4.Sa.SemiAlg T ∧ Bornology.IsBounded T ∧ (∃ U, IsOpen U ∧ T = _root_.closure T ∩ U) ∧ Nonempty (Cls0 v ≃ₜ T) := by
    intro d V _ v hv
    obtain ⟨κ, fκ, T, a, b, ⟨H⟩⟩ := closed_model d V v hv
    have := b.locallyCompactSpace
    refine ⟨H.isClosedEmbedding.locallyCompactSpace, κ, inferInstance, bl '' T, ?_⟩
    obtain ⟨c1, c2, c3, ⟨H'⟩⟩ := ball_model a b
    exact ⟨c1, c2, c3, ⟨H.trans H'⟩⟩
  refine ⟨?_, ?_, three, ?_⟩
  · rintro n k E P g X rfl hX d hd N
    exact weak_spaces d k ((le_max_left _ _).trans hd) ((le_max_right _ _).trans hd) (Fin n) E g P hX N
  · intro n ι _ K L hK hL hLK hn hne d hd N
    refine complex_space d n ((le_max_left _ _).trans hd) ((le_max_right _ _).trans hd) ι K L hK hL hn ?_ N
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
    exact hne (h.antisymm fun x ⟨a, b, F, hF, c⟩ => ⟨a, b, F, hLK hF, c⟩)
  · intro L3 X _ _
    constructor
    · rintro ⟨d, V, fV, v, hv, ⟨H⟩⟩
      obtain ⟨-, κ, _, T, a, b, c, ⟨H1⟩⟩ := three d V v hv
      obtain ⟨ι, fι, K, L, h1, h2, h3, ⟨H2⟩⟩ := complex_model L3 b a c
      exact ⟨ι, fι, K, L, h1, h2, h3, ⟨(H.trans H1).trans H2⟩⟩
    · rintro ⟨ι, fι, K, L, h1, h2, -, ⟨H⟩⟩
      obtain ⟨x⟩ := ‹Nonempty X›
      obtain ⟨V, fV, v, -, hv, ⟨H'⟩⟩ := complex_space (Fintype.card ι + 4) (Fintype.card ι) (by omega) (by omega) ι K L h1 h2 (fun F _ => (Finset.card_le_univ F).trans (Nat.le_succ _)) ⟨_, (H x).2⟩ 0
      exact ⟨_, V, fV, v, hv, ⟨H.trans H'.symm⟩⟩

example : type_of% @PL.N1.thm_C := @thm_C_short

end Short4.A
