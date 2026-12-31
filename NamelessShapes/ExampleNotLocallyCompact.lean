/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.Challenge
public import NamelessShapes.Statements
public import Library.Polytopes.ClassSpaces

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Example 6.2 of the paper on shape spaces: an open triangle with one corner is not a shape space

=== HAND PROOF
Printed: Not every semialgebraic set is a shape space, with or without names. Let X be an open triangle together with one of its corners. The corner has no compact neighbourhood in X. So X is not locally compact, and by Theorem A (iii) it is not homeomorphic to any M_0(P). It is not homeomorphic to any M(P) either, because basic sets are locally compact.

1. Let a, b, c be the corners, and write p(s, t) = a + s(b - a) + t(c - a). The numbers s and t are determined by the point p(s, t), because a, b, c are affinely independent. X consists of a = p(0, 0) and of the points p(s, t) with s, t > 0 and s + t < 1. The numbers s and t are polynomials of degree 1 in the coordinates of the point. So X is semialgebraic (`triangle_semialgebraic`). For the corners (0,0), (1,0), (0,1) these polynomials have rational coefficients (`triangle_rational`).

2. The corner a has no compact neighbourhood in X (`corner_no_compact`). Let N be a compact neighbourhood of a in X. Then N is closed in the plane. There is δ > 0, δ ≤ 1/3, such that N contains all points p(δ, t) with 0 < t ≤ δ. For t → 0 these points converge to p(δ, 0). So p(δ, 0) is in N, but it is not in X.

3. So X is not locally compact. By Theorem A (iii) the space M_0(P) is locally compact for each polytope P, so it is not homeomorphic to X.

4. A basic set is the intersection of a closed set (the equations) and an open set (the strict inequalities). So it is locally closed in ℝ^n, and it is locally compact (`basic_locallyCompact`). M(P) is homeomorphic to a basic set for each polytope P. So M(P) is locally compact, and it is not homeomorphic to X.

=== STATEMENTS
* example_6_2 : all claims of the printed example, for each open triangle and each choice of the corner. The first corner in the list a, b, c is the corner that belongs to X.
  Reader verdict: SAME as the printed Example 6.2. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
Differences between the statement and the paper: (1) "Semialgebraic" is stated over ℝ for each triangle and over ℚ for one triangle. The paper does not say which field it means. (2) A triangle is given by three affinely independent points of ℝ².
-/

open Set Topology

namespace NamelessShapes.Examples

open NamelessShapes.Challenge

/-- The open triangle with the corners `a`, `b`, `c`, together with the corner `a`. -/
def triangleWithCorner (a b c : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {x | x = a ∨ ∃ r s t : ℝ, 0 < r ∧ 0 < s ∧ 0 < t ∧ r + s + t = 1 ∧ x = r • a + s • b + t • c}

/-- Basic sets are locally compact. -/
theorem basic_locallyCompact {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (hS : IsBasic S) : LocallyCompactSpace S := by
  obtain ⟨E, P, rfl⟩ := hS
  have e : {x : ν → ℝ | (∀ f ∈ E, MvPolynomial.aeval x f = 0) ∧ ∀ f ∈ P, 0 < MvPolynomial.aeval x f} =
      (⋂ f ∈ E, {x | MvPolynomial.aeval x f = (0 : ℝ)}) ∩ ⋂ f ∈ P, {x | (0 : ℝ) < MvPolynomial.aeval x f} := by
    ext x; simp
  have h1 : IsClosed (⋂ f ∈ E, {x : ν → ℝ | MvPolynomial.aeval x f = (0 : ℝ)}) := isClosed_biInter fun f _ => isClosed_eq (PT4.G.aeval_cont f) continuous_const
  have h2 : IsOpen (⋂ f ∈ P, {x : ν → ℝ | (0 : ℝ) < MvPolynomial.aeval x f}) := isOpen_biInter_finset fun f _ => isOpen_lt continuous_const (PT4.G.aeval_cont f)
  rw [e]
  exact (h1.isLocallyClosed.inter h2.isLocallyClosed).locallyCompactSpace

/-- The coordinates of a point in the frame `a; b - a, c - a` are unique. -/
theorem frame {a b c : Fin 2 → ℝ} (h : AffineIndependent ℝ ![a, b, c]) : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0 := by
  intro h0
  rw [affineIndependent_iff] at h
  -- a relation between the three corners
  have key : ∀ p q : ℝ, p • (b - a) + q • (c - a) = 0 → p = 0 ∧ q = 0 := fun p q hpq => by
    have := h Finset.univ ![-(p + q), p, q] (by simp [Fin.sum_univ_three]) (by
      rw [← hpq]; simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      module)
    exact ⟨this 1 (Finset.mem_univ _), this 2 (Finset.mem_univ _)⟩
  have k1 := key (c 1 - a 1) (-(b 1 - a 1)) (by ext i; fin_cases i <;> simp <;> linarith)
  have k2 := key (c 0 - a 0) (-(b 0 - a 0)) (by ext i; fin_cases i <;> simp <;> linarith)
  have := key 1 0 (by
    ext i; fin_cases i <;> simp <;> linarith [k1.2, k2.2])
  exact one_ne_zero this.1

section

variable {a b c : Fin 2 → ℝ}

/-- The point `a + s (b - a) + t (c - a)`. -/
def pt (a b c : Fin 2 → ℝ) (s t : ℝ) : Fin 2 → ℝ := a + s • (b - a) + t • (c - a)

theorem pt_inj (h : AffineIndependent ℝ ![a, b, c]) {s t s' t' : ℝ} (e : pt a b c s t = pt a b c s' t') : s = s' ∧ t = t' := by
  have hD := frame h
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  simp only [pt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e0 e1
  constructor
  · refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (s - s') * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) = 0)).resolve_right hD)
    linear_combination (c 1 - a 1) * e0 - (c 0 - a 0) * e1
  · refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (t - t') * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) = 0)).resolve_right hD)
    linear_combination (b 0 - a 0) * e1 - (b 1 - a 1) * e0

theorem mem_iff {x : Fin 2 → ℝ} : x ∈ triangleWithCorner a b c ↔ x = a ∨ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t < 1 ∧ x = pt a b c s t := by
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨r, s, t, hr, hs, ht, h1, rfl⟩
    refine ⟨s, t, hs, ht, by linarith, ?_⟩
    obtain rfl : r = 1 - s - t := by linarith
    simp only [pt]; module
  · rintro ⟨s, t, hs, ht, h1, rfl⟩
    exact ⟨1 - s - t, s, t, by linarith, hs, ht, by ring, by simp only [pt]; module⟩

/-- The corner. -/
def corner (a b c : Fin 2 → ℝ) : triangleWithCorner a b c := ⟨a, Or.inl rfl⟩

/-- The corner has no compact neighbourhood: a compact neighbourhood contains points of the open triangle near a point of a side, so it contains this point of the side. -/
theorem corner_no_compact (h : AffineIndependent ℝ ![a, b, c]) (N : Set (triangleWithCorner a b c)) (hN : N ∈ 𝓝 (corner a b c)) : ¬ IsCompact N := by
  intro cN
  obtain ⟨U, hU, hUN⟩ := mem_nhds_subtype _ _ _ |>.1 hN
  have cK : IsClosed (Subtype.val '' N : Set (Fin 2 → ℝ)) := (cN.image continuous_subtype_val).isClosed
  have c2 : Continuous fun p : ℝ × ℝ => pt a b c p.1 p.2 := by unfold pt; fun_prop
  have h0 : pt a b c 0 0 = a := by simp [pt]
  have hU' : (fun p : ℝ × ℝ => pt a b c p.1 p.2) ⁻¹' U ∈ 𝓝 ((0, 0) : ℝ × ℝ) := c2.continuousAt.preimage_mem_nhds (by show U ∈ 𝓝 (pt a b c 0 0); rw [h0]; exact hU)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hU'
  let δ := min (ε / 2) (1 / 3)
  have d0 : 0 < δ := by positivity
  have d1 : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have d2 : δ ≤ 1 / 3 := min_le_right _ _
  -- the points over the side
  have inK : ∀ t, 0 < t → t ≤ δ → pt a b c δ t ∈ (Subtype.val '' N : Set (Fin 2 → ℝ)) := fun t t0 t1 => by
    have m : pt a b c δ t ∈ triangleWithCorner a b c := mem_iff.2 (Or.inr ⟨δ, t, d0, t0, by linarith, rfl⟩)
    refine ⟨⟨_, m⟩, hUN ?_, rfl⟩
    refine hb (show ((δ, t) : ℝ × ℝ) ∈ Metric.ball (0, 0) ε from ?_)
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos d0, abs_of_pos t0]
    exact ⟨d1, t1.trans_lt d1⟩
  have lim : Filter.Tendsto (fun t => pt a b c δ t) (𝓝[>] 0) (𝓝 (pt a b c δ 0)) :=
    ((c2.comp (Continuous.prodMk_right δ)).tendsto 0).mono_left nhdsWithin_le_nhds
  have side : pt a b c δ 0 ∈ (Subtype.val '' N : Set (Fin 2 → ℝ)) := cK.mem_of_tendsto lim (by
    filter_upwards [Ioc_mem_nhdsGT d0] with t ht using inK t ht.1 ht.2)
  obtain ⟨⟨x, hx⟩, -, e⟩ := side
  change x = _ at e
  subst e
  rcases mem_iff.1 hx with e | ⟨s, t, -, ht, -, e⟩
  · exact d0.ne' (pt_inj h (e.trans h0.symm)).1
  · exact ht.ne (pt_inj h e).2

theorem triangle_not_locallyCompact (h : AffineIndependent ℝ ![a, b, c]) : ¬ LocallyCompactSpace (triangleWithCorner a b c) := fun _ => by
  obtain ⟨N, h1, h2⟩ := exists_compact_mem_nhds (corner a b c)
  exact corner_no_compact h N h2 h1

/-- The triangle with a corner is semialgebraic. -/
theorem triangle_semialgebraic (h : AffineIndependent ℝ ![a, b, c]) : IsRealSemialgebraic (triangleWithCorner a b c) := by
  classical
  have hD := frame h
  set D := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) with eD
  let X (i : Fin 2) : MvPolynomial (Fin 2) ℝ := MvPolynomial.X i - MvPolynomial.C (a i)
  let S : MvPolynomial (Fin 2) ℝ := MvPolynomial.C D⁻¹ * (X 0 * MvPolynomial.C (c 1 - a 1) - X 1 * MvPolynomial.C (c 0 - a 0))
  let T : MvPolynomial (Fin 2) ℝ := MvPolynomial.C D⁻¹ * (X 1 * MvPolynomial.C (b 0 - a 0) - X 0 * MvPolynomial.C (b 1 - a 1))
  have eS : ∀ x, MvPolynomial.eval x S = D⁻¹ * ((x 0 - a 0) * (c 1 - a 1) - (x 1 - a 1) * (c 0 - a 0)) := fun x => by simp [S, X]
  have eT : ∀ x, MvPolynomial.eval x T = D⁻¹ * ((x 1 - a 1) * (b 0 - a 0) - (x 0 - a 0) * (b 1 - a 1)) := fun x => by simp [T, X]
  have recon : ∀ x, x = pt a b c (MvPolynomial.eval x S) (MvPolynomial.eval x T) := fun x => by
    have h1 : D⁻¹ * D = 1 := inv_mul_cancel₀ hD
    rw [eS, eT]
    ext i
    fin_cases i
    · simp only [pt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Fin.zero_eta]
      linear_combination (-(x 0 - a 0)) * h1 + D⁻¹ * (x 0 - a 0) * eD
    · simp only [pt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Fin.mk_one]
      linear_combination (-(x 1 - a 1)) * h1 + D⁻¹ * (x 1 - a 1) * eD
  refine ⟨{{x | (∀ f ∈ Finset.univ.image X, MvPolynomial.eval x f = 0) ∧ ∀ f ∈ (∅ : Finset (MvPolynomial (Fin 2) ℝ)), 0 < MvPolynomial.eval x f},
    {x | (∀ f ∈ (∅ : Finset (MvPolynomial (Fin 2) ℝ)), MvPolynomial.eval x f = 0) ∧ ∀ f ∈ ({S, T, 1 - S - T} : Finset (MvPolynomial (Fin 2) ℝ)), 0 < MvPolynomial.eval x f}},
    by simp, ?_, ?_⟩
  · rintro A (rfl | rfl)
    exacts [⟨_, _, rfl⟩, ⟨_, _, rfl⟩]
  · ext x
    rw [mem_iff, sUnion_insert, sUnion_singleton]
    refine or_congr ?_ ?_
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff, Finset.notMem_empty, false_implies, implies_true, and_true, mem_ofPred_eq, X,
        map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero, funext_iff]
    · simp only [Finset.notMem_empty, false_implies, implies_true, true_and, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, mem_ofPred_eq, map_sub, map_one]
      constructor
      · rintro ⟨s, t, hs, ht, h1, e⟩
        obtain ⟨e1, e2⟩ := pt_inj h (e.symm.trans (recon x))
        rw [← e1, ← e2]
        exact ⟨hs, ht, by linarith⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨_, _, h1, h2, by linarith, recon x⟩

end

/-- The triangle with the corners `(0,0)`, `(1,0)`, `(0,1)`, together with the corner `(0,0)`, is semialgebraic over `ℚ`. -/
theorem triangle_rational : IsSemialgebraic (triangleWithCorner ![0, 0] ![1, 0] ![0, 1]) := by
  classical
  let X (i : Fin 2) : MvPolynomial (Fin 2) ℚ := MvPolynomial.X i
  refine ⟨{{x | (∀ f ∈ Finset.univ.image X, MvPolynomial.aeval x f = 0) ∧ ∀ f ∈ (∅ : Finset (MvPolynomial (Fin 2) ℚ)), 0 < MvPolynomial.aeval x f},
    {x | (∀ f ∈ (∅ : Finset (MvPolynomial (Fin 2) ℚ)), MvPolynomial.aeval x f = 0) ∧ ∀ f ∈ ({X 0, X 1, 1 - X 0 - X 1} : Finset (MvPolynomial (Fin 2) ℚ)), 0 < MvPolynomial.aeval x f}},
    by simp, ?_, ?_⟩
  · rintro A (rfl | rfl)
    exacts [⟨_, _, rfl⟩, ⟨_, _, rfl⟩]
  · ext x
    rw [mem_iff, sUnion_insert, sUnion_singleton]
    refine or_congr ?_ ?_
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, Finset.notMem_empty, false_implies, implies_true, and_true, mem_ofPred_eq, X]
      constructor
      · rintro rfl f i rfl
        fin_cases i <;> simp
      · intro h
        ext i
        have := h _ i rfl
        rw [MvPolynomial.aeval_X] at this
        rw [this]; fin_cases i <;> simp
    · have e : ∀ s t : ℝ, x = pt ![0, 0] ![1, 0] ![0, 1] s t ↔ x 0 = s ∧ x 1 = t := fun s t => by
        simp [pt, funext_iff, Fin.forall_fin_two]
      simp only [e, Finset.notMem_empty, false_implies, implies_true, true_and, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, mem_ofPred_eq, map_sub, map_one, X, MvPolynomial.aeval_X]
      constructor
      · rintro ⟨s, t, hs, ht, h1, rfl, rfl⟩
        exact ⟨hs, ht, by linarith⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨_, _, h1, h2, by linarith, rfl, rfl⟩

/-- The shape space with names of a polytope is locally compact, because it is homeomorphic to a basic set. -/
theorem shapeSpace_locallyCompact {d : ℕ} {V : Type} [Finite V] {v : V → Fin d → ℝ} (hv : IsPolytope v) : LocallyCompactSpace (ShapeSpace v) := by
  obtain ⟨ν, _, S, hS, ⟨H⟩⟩ := PT4.Spc.bs_cls hv
  have := basic_locallyCompact hS
  exact H.symm.isClosedEmbedding.locallyCompactSpace

/-- **Example 6.2**, as a proposition. Let `X` be an open triangle together with one of its corners. Then `X` is semialgebraic; the corner has no compact neighbourhood in `X`; `X` is not locally compact;
it is not homeomorphic to the shape space without names of any polytope, and not to the shape space with names of any polytope. Basic sets are locally compact. The triangle with the corners `(0,0)`, `(1,0)`,
`(0,1)`, with the corner `(0,0)`, is semialgebraic over `ℚ`. -/
def Example_6_2 : Prop :=
  (∀ a b c : Fin 2 → ℝ, AffineIndependent ℝ ![a, b, c] →
    IsRealSemialgebraic (triangleWithCorner a b c) ∧
    (∀ N ∈ 𝓝 (corner a b c), ¬ IsCompact N) ∧
    ¬ LocallyCompactSpace (triangleWithCorner a b c) ∧
    ∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v →
      IsEmpty (ShapeSpace₀ v ≃ₜ triangleWithCorner a b c) ∧ IsEmpty (ShapeSpace v ≃ₜ triangleWithCorner a b c)) ∧
  (∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)), IsBasic S → LocallyCompactSpace S) ∧
  IsSemialgebraic (triangleWithCorner ![0, 0] ![1, 0] ![0, 1]) ∧ AffineIndependent ℝ ![(![0, 0] : Fin 2 → ℝ), ![1, 0], ![0, 1]]

/-- **Example 6.2.** -/
theorem example_6_2 : Example_6_2 := by
  refine ⟨fun a b c h => ⟨triangle_semialgebraic h, corner_no_compact h, triangle_not_locallyCompact h, fun d V _ v hv => ⟨⟨fun H => ?_⟩, ⟨fun H => ?_⟩⟩⟩,
    fun ν _ S hS => basic_locallyCompact hS, triangle_rational, ?_⟩
  · have : LocallyCompactSpace (ShapeSpace₀ v) := (NamelessShapes.thm_C.2.2.1 d V v hv).1
    exact triangle_not_locallyCompact h H.symm.isClosedEmbedding.locallyCompactSpace
  · have := shapeSpace_locallyCompact hv
    exact triangle_not_locallyCompact h H.symm.isClosedEmbedding.locallyCompactSpace
  · rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3), ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3)), linearIndependent_fin2]
    refine ⟨fun h => ?_, fun r h => ?_⟩
    · simpa [finSuccAboveEquiv] using congrFun h 1
    · simpa [finSuccAboveEquiv] using congrFun h 0

end NamelessShapes.Examples
