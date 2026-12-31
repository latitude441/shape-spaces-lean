/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.Challenge
public import Library.ThirdParty.Semialgebraic.Triangulation.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Theorem 6.1 of the paper on shape spaces: the triangulation theorem of Łojasiewicz, proved; part 1 of the proof is a changed copy of a proof in PaperLib (https://github.com/google-deepmind/formal-papers)

=== HAND PROOF
Printed: Theorem 6.1 (Łojasiewicz 1964, Theorem 3, p. 464). Let B be a bounded semialgebraic set in ℝ^m. There are a finite simplicial complex 𝒦 and a homeomorphism from |𝒦| onto the closure of B that takes each open simplex into B or into the complement of B. The paper cites this theorem and does not prove it.

The proof here has two parts.

1. The triangulation of a compact set (`AlgebraicGeometry.exists_triangulation_compact_semialgebraic`, from the third-party folder; a changed copy of a proof in PaperLib (https://github.com/google-deepmind/formal-papers)). Let S ⊆ ℝ^n be compact and semialgebraic, and let T_1, …, T_k be closed semialgebraic subsets of S. Then there are a finite complex K, a homeomorphism Φ : |K| → S and subcomplexes P_1, …, P_k of K such that Φ(x) is in T_j if and only if the support of x is in P_j. The proof is by induction on n. A linear shear makes the polynomials that define S and the T_j have constant leading coefficients in one variable. A cylindrical decomposition of ℝ^n is adapted to these polynomials. The induction hypothesis gives a triangulation of a compact set in ℝ^(n-1) that is adapted to the base cells, and it is lifted to the graphs of the roots and to the bands between them, one cell after another, in the order of the dimension.

2. From closed sets to B (`triangulation`). Write B as a finite union of sets A = {x : f(x) = 0 for f in E_A, h(x) > 0 for h in P_A}. For each A let T_A be the set of the x in the closure of B with f(x) = 0 for f in E_A and h(x) ≥ 0 for h in P_A, and let T'_A be the set of the x in T_A where the product of the h in P_A is 0. These sets are closed and semialgebraic, and the closure of B is compact and semialgebraic. For x in the closure of B, x is in A if and only if x is in T_A and not in T'_A. So x is in B if and only if this holds for some A. Apply part 1 to the closure of B with the sets T_A and T'_A. Whether Φ(x) is in B depends only on the support of x. The points of an open simplex have the same support. So Φ takes each open simplex into B or into the complement of B.

The points of |K| are finitely supported functions in part 1 and functions on the finite vertex set here; `realization_space` is the homeomorphism between the two spaces.

=== STATEMENTS
* theorem_6_1 : the printed Theorem 6.1, with no hypothesis. The proposition `Theorem_6_1` is written with the definitions `IsRealSemialgebraic`, `IsComplex` and `space` of `Challenge.lean`.
  Reader verdict: SAME as the printed Theorem 6.1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* triangulation : the same for a set in ℝ^ν with any finite index set ν.
  Reader verdict: SAME as the printed Theorem 6.1, after a change of the names of the coordinates
Differences between the statement and the paper: (1) A finite simplicial complex is an abstract complex on a finite vertex set ι, and |𝒦| is the set of the points of ℝ^ι with coordinates ≥ 0 and sum 1 whose support is in 𝒦. (2) The open simplex of F is the set of the points of |𝒦| with the support F. (3) "Semialgebraic" is over ℝ.

The proposition `PT4.Cor.Lojasiewicz` of the library is the hypothesis of part (iv) in `NamelessShapes.thm_C` and in the second proof `Short4.A.thm_C_short`. It says in addition that the complex consists of simplices of the space ℝ^m that contains B. So it is stronger than the printed Theorem 6.1, and it follows from the original theorem. It is not proved here, and `NamelessShapes.Solution.theorem_A` does not use it. The original theorem of Łojasiewicz also says more than Theorem 6.1: it treats finitely many bounded sets at the same time, the complex lies in the same affine space, the homeomorphism is semialgebraic, and it is an analytic isomorphism on each open simplex. These four claims are not in the statement here, and the paper does not use them.
-/

open Set Topology

namespace NamelessShapes.Triangulation

open NamelessShapes.Challenge

/-- A set that is semialgebraic over `ℝ` (a finite union of sets given by equations and strict inequalities) belongs to the algebra of sets that the polynomial conditions generate. -/
theorem semialgebraic_of_union {ν : Type} {B : Set (ν → ℝ)} (h : IsRealSemialgebraic B) : TauCeti.IsSemialgebraic B := by
  classical
  obtain ⟨F, hF, h1, rfl⟩ := h
  rw [sUnion_eq_biUnion]
  refine TauCeti.IsSemialgebraic.biUnion hF fun A hA => ?_
  obtain ⟨E, P, rfl⟩ := h1 A hA
  have e : {x : ν → ℝ | (∀ f ∈ E, MvPolynomial.eval x f = 0) ∧ ∀ f ∈ P, 0 < MvPolynomial.eval x f} =
      (⋂ f ∈ (E : Set (MvPolynomial ν ℝ)), {x | MvPolynomial.eval x f = 0}) ∩ ⋂ f ∈ (P : Set (MvPolynomial ν ℝ)), {x | 0 < MvPolynomial.eval x f} := by
    ext x; simp
  rw [e]
  exact (TauCeti.IsSemialgebraic.biInter E.finite_toSet fun f _ => TauCeti.isSemialgebraic_eval_eq_zero f).inter
    (TauCeti.IsSemialgebraic.biInter P.finite_toSet fun f _ => TauCeti.isSemialgebraic_eval_pos f)

/-- The polyhedron of a finite abstract complex in the library is the space `|K|` of the paper. -/
theorem realization_space {m : ℕ} (K : AbstractSimplicialComplex (Fin m)) :
    IsComplex {F : Finset (Fin m) | F ∈ K} ∧
      ∃ G : space {F : Finset (Fin m) | F ∈ K} ≃ₜ AbstractSimplicialComplex.Realization K, ∀ x i, (G x).1 i = x.1 i := by
  classical
  refine ⟨fun F hF => ⟨K.isRelLowerSet_faces.prop_of_mem hF, fun F' h h' => K.isRelLowerSet_faces.mem_of_le hF h h'⟩, ?_⟩
  have fwd : ∀ x : AbstractSimplicialComplex.Realization K, (x.1 : Fin m → ℝ) ∈ space {F : Finset (Fin m) | F ∈ K} := fun x => by
    refine ⟨fun i => AbstractSimplicialComplex.Realization.nonneg K x i, ?_, x.1.support, AbstractSimplicialComplex.support_mem K x, fun i => Finsupp.mem_support_iff⟩
    have h := AbstractSimplicialComplex.Realization.sum_eq_one K x
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h
  have bwd : ∀ x : space {F : Finset (Fin m) | F ∈ K}, ∃ y : AbstractSimplicialComplex.Realization K, ∀ i, y.1 i = x.1 i := by
    rintro ⟨x, h0, h1, F, hF, h2⟩
    refine ⟨⟨Finsupp.equivFunOnFinite.symm x, ?_⟩, fun i => rfl⟩
    refine AbstractSimplicialComplex.mem_realization_iff.2 ⟨F, hF, ?_⟩
    have e : (Finsupp.equivFunOnFinite.symm x : Fin m →₀ ℝ) = ∑ i ∈ F, x i • Finsupp.single i (1 : ℝ) := by
      ext j
      rw [Finsupp.finsetSum_apply]
      simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      split_ifs with hj
      · rfl
      · show x j = 0
        by_contra h; exact hj ((h2 j).2 h)
    rw [e]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) ?_ fun i hi => subset_convexHull ℝ _ (Finset.mem_coe.2 ((@Finset.mem_image _ _ (_) _ _ _).2 ⟨i, hi, rfl⟩))
    rw [← h1]
    exact Finset.sum_subset (Finset.subset_univ F) fun i _ hi => by by_contra h; exact hi ((h2 i).2 h)
  let f : AbstractSimplicialComplex.Realization K → space {F : Finset (Fin m) | F ∈ K} := fun x => ⟨(x.1 : Fin m → ℝ), fwd x⟩
  have cf : Continuous f := (AbstractSimplicialComplex.continuous_realization_coe K).subtype_mk _
  have bf : Function.Bijective f := by
    refine ⟨fun x y h => AbstractSimplicialComplex.injective_realization_coe K (congrArg Subtype.val h), fun x => ?_⟩
    obtain ⟨y, hy⟩ := bwd x
    exact ⟨y, Subtype.ext (funext hy)⟩
  let G : AbstractSimplicialComplex.Realization K ≃ₜ space {F : Finset (Fin m) | F ∈ K} := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bf) cf
  refine ⟨G.symm, fun x i => ?_⟩
  have h : f (G.symm x) = x := G.apply_symm_apply x
  exact congrFun (congrArg Subtype.val h) i

/-- **Theorem 6.1** for a finite set `ν` of coordinates. -/
theorem triangulation {ν : Type} [Finite ν] {B : Set (ν → ℝ)} (hb : Bornology.IsBounded B) (hs : IsRealSemialgebraic B) :
    ∃ (ι : Type) (_ : Fintype ι) (K : Set (Finset ι)) (τ : space K ≃ₜ closure B), IsComplex K ∧
      ∀ F ∈ K, (∀ x : space K, (∀ i, i ∈ F ↔ x.1 i ≠ 0) → (τ x : ν → ℝ) ∈ B) ∨ ∀ x : space K, (∀ i, i ∈ F ↔ x.1 i ≠ 0) → (τ x : ν → ℝ) ∉ B := by
  classical
  cases nonempty_fintype ν
  have sB := (semialgebraic_of_union hs).closure
  obtain ⟨A, hA, h1, h2⟩ := hs
  have := hA.fintype
  -- the coordinates numbered by `Fin n`
  let e := Fintype.equivFin ν
  let H : (Fin (Fintype.card ν) → ℝ) ≃ₜ (ν → ℝ) :=
    { toFun := fun y => y ∘ e, invFun := fun x => x ∘ e.symm, left_inv := fun y => by ext i; simp, right_inv := fun x => by ext i; simp
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  -- the closed sets
  choose E P hEP using fun a : A => h1 a.1 a.2
  let T : A × Bool → Set (ν → ℝ) := fun a => closure B ∩ {x | (∀ f ∈ E a.1, MvPolynomial.eval x f = 0) ∧ (∀ f ∈ P a.1, 0 ≤ MvPolynomial.eval x f) ∧
    (a.2 = true → MvPolynomial.eval x (∏ f ∈ P a.1, f) = 0)}
  have eT : ∀ a, T a = closure B ∩ ((⋂ f ∈ (E a.1 : Set (MvPolynomial ν ℝ)), {x | MvPolynomial.eval x f = 0}) ∩
      ((⋂ f ∈ (P a.1 : Set (MvPolynomial ν ℝ)), {x | 0 ≤ MvPolynomial.eval x f}) ∩ if a.2 = true then {x | MvPolynomial.eval x (∏ f ∈ P a.1, f) = 0} else univ)) := fun a => by
    ext x; rcases a with ⟨a, _ | _⟩ <;> simp [T]
  have cT : ∀ a, IsClosed (T a) := fun a => by
    rw [eT]
    refine isClosed_closure.inter ((isClosed_biInter fun f _ => isClosed_eq (MvPolynomial.continuous_eval f) continuous_const).inter
      ((isClosed_biInter fun f _ => isClosed_le continuous_const (MvPolynomial.continuous_eval f)).inter ?_))
    split_ifs
    exacts [isClosed_eq (MvPolynomial.continuous_eval _) continuous_const, isClosed_univ]
  have sT : ∀ a, TauCeti.IsSemialgebraic (T a) := fun a => by
    rw [eT]
    refine sB.inter ((TauCeti.IsSemialgebraic.biInter (E a.1).finite_toSet fun f _ => TauCeti.isSemialgebraic_eval_eq_zero f).inter
      ((TauCeti.IsSemialgebraic.biInter (P a.1).finite_toSet fun f _ => TauCeti.isSemialgebraic_eval_nonneg f).inter ?_))
    split_ifs
    exacts [TauCeti.isSemialgebraic_eval_eq_zero _, TauCeti.isSemialgebraic_univ]
  -- a point of the closure is in B iff it is in some T (a, false) and not in T (a, true)
  have mB : ∀ x ∈ closure B, (x ∈ B ↔ ∃ a : A, x ∈ T (a, false) ∧ x ∉ T (a, true)) := fun x hx => by
    have k : ∀ a : A, x ∈ a.1 ↔ x ∈ T (a, false) ∧ x ∉ T (a, true) := fun a => by
      rw [show x ∈ a.1 ↔ _ from Set.ext_iff.1 (hEP a) x]
      simp only [T, mem_inter_iff, hx, true_and, mem_ofPred_eq, forall_const, Bool.false_eq_true, false_implies, and_true, map_prod, Finset.prod_eq_zero_iff]
      constructor
      · rintro ⟨a1, a2⟩
        exact ⟨⟨a1, fun f hf => (a2 f hf).le⟩, fun ⟨_, _, f, hf, h⟩ => (a2 f hf).ne' h⟩
      · rintro ⟨⟨a1, a2⟩, a3⟩
        exact ⟨a1, fun f hf => lt_of_le_of_ne (a2 f hf) fun h => a3 ⟨a1, a2, f, hf, h.symm⟩⟩
    constructor
    · intro h
      rw [h2] at h
      obtain ⟨a, ha, h⟩ := h
      exact ⟨⟨a, ha⟩, (k ⟨a, ha⟩).1 h⟩
    · rintro ⟨a, h⟩
      rw [h2]
      exact ⟨a.1, a.2, (k a).2 h⟩
  -- the triangulation of the closure with these closed subsets
  let q := Fintype.equivFin (A × Bool)
  have cS : IsCompact (H ⁻¹' closure B) := H.isCompact_preimage.2 hb.isCompact_closure
  obtain ⟨m, K, Φ, Q, -, hQ⟩ := AlgebraicGeometry.exists_triangulation_compact_semialgebraic cS (sB.preimage_comp e) (T := fun j => H ⁻¹' T (q.symm j))
    (fun j => preimage_mono inter_subset_left) (fun j => (cT _).preimage H.continuous) (fun j => (sT _).preimage_comp e)
  obtain ⟨hK, G, hG⟩ := realization_space K
  let R : (H ⁻¹' closure B : Set (Fin (Fintype.card ν) → ℝ)) ≃ₜ closure B := H.sets rfl
  let τ := (G.trans Φ).trans R
  have hτ : ∀ x, (τ x : ν → ℝ) = H (Φ (G x)).1 := fun x => rfl
  -- membership depends on the support only
  have sup : ∀ F ∈ {F : Finset (Fin m) | F ∈ K}, ∀ x : space {F : Finset (Fin m) | F ∈ K}, (∀ i, i ∈ F ↔ x.1 i ≠ 0) →
      ((τ x : ν → ℝ) ∈ B ↔ ∃ a : A, F ∈ Q (q (a, false)) ∧ F ∉ Q (q (a, true))) := fun F _ x hx => by
    have e1 : (G x).1.support = F := by
      ext i; rw [Finsupp.mem_support_iff, hG, hx]
    have e2 : ∀ a, (τ x : ν → ℝ) ∈ T a ↔ F ∈ Q (q a) := fun a => by
      have := hQ (q a) (G x)
      rw [e1, Equiv.symm_apply_apply] at this
      rw [hτ]; exact this
    rw [mB _ (τ x).2]
    simp only [e2]
  refine ⟨Fin m, inferInstance, {F | F ∈ K}, τ, hK, fun F hF => ?_⟩
  by_cases h : ∃ a : A, F ∈ Q (q (a, false)) ∧ F ∉ Q (q (a, true))
  · exact Or.inl fun x hx => (sup F hF x hx).2 h
  · exact Or.inr fun x hx k => h ((sup F hF x hx).1 k)

/-- **Theorem 6.1**, as a proposition. Let `B` be a bounded semialgebraic set in `ℝ^m`. There are a finite simplicial complex `K` and a homeomorphism from `|K|` onto the closure of `B` that takes each
open simplex into `B` or into the complement of `B`. The open simplex of `F` in `K` is the set of the points of `|K|` with the support `F`. -/
def Theorem_6_1 : Prop :=
  ∀ (m : ℕ) (B : Set (Fin m → ℝ)), Bornology.IsBounded B → IsRealSemialgebraic B →
    ∃ (ι : Type) (_ : Fintype ι) (K : Set (Finset ι)) (τ : space K ≃ₜ closure B), IsComplex K ∧
      ∀ F ∈ K, (∀ x : space K, (∀ i, i ∈ F ↔ x.1 i ≠ 0) → (τ x : Fin m → ℝ) ∈ B) ∨ ∀ x : space K, (∀ i, i ∈ F ↔ x.1 i ≠ 0) → (τ x : Fin m → ℝ) ∉ B

/-- **Theorem 6.1.** -/
theorem theorem_6_1 : Theorem_6_1 := fun _ _ hb hs => triangulation hb hs

end NamelessShapes.Triangulation
