/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFaces.NumberFields
public import Library.AllDims.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: a part of the proof of Theorem A (iii). Written from the Lean proof.

For a finite family x = (x_a) of points let E(x) be the list of the sum of all squares of the coordinates and of all coefficients of the product over a of t - sum_i u_i x_(a,i), as a polynomial in t and the u_i. (1) E does not change when the family is permuted. (2) If E(x) = E(y), then each y_b is some x_a: put t = sum_i u_i y_(b,i); then one factor of the product for x is the zero polynomial. (3) E is proper, because the sum of the squares is one of its coordinates.
Let j(y) be the family of the points f_a(y), and p = E after j. By (1) and (2) the fibres of p are the orbits. The basic set S is the intersection of a closed set F and an open set W. Let C be the closure of j(S) and D the part of C whose member for the identity is not in W. A point of C outside D is a value of j. So p(S) is E(C) without E(D), and both of these are closed, by (3). The same argument shows that p is a closed map to its image, so it is a quotient map. The image is semialgebraic over Q by the projection theorem.

=== STATEMENTS
* orbit_set : Let S be a basic set over Q and let f_a, a in a finite set, be regular maps from S to S, one of them the identity, such that for each a there is a permutation pi with f_b f_a = f_(pi(b)) for all b. Then there are a locally closed set T, semialgebraic over Q, and a quotient map p from S to T such that p(y) = p(y') if and only if y' = f_a(y) for some a.
* eI_sep : If two finite families of points of R^n with the same index set have the same invariants E, then each point of one family is a point of the other.
* eI_perm : The invariants E do not change when the family is permuted.
* eI_proper : The map E is proper.
-/

/-! # Nameless spaces exact: orbit sets

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.G MvPolynomial Set Topology

namespace PT4.Cor

open PU6 (IsPolytope IsCombIso IsProjIso)

open PT4.Sa (SemiAlg)

section inv

variable (α ν : Type) [Fintype α] [Fintype ν]

/-- the product of the t - sum_i u_i x_(a,i) over all a, with t = X none and u_i = X (some i) -/
noncomputable def pP : MvPolynomial (Option ν) (MvPolynomial (α × ν) ℚ) := ∏ a : α, (X none - ∑ i : ν, C (X (a, i)) * X (some i))

/-- the invariants: the sum of all squares, and the coefficients of the product -/
noncomputable def inv : Option (pP α ν).support → MvPolynomial (α × ν) ℚ := fun o => o.elim (∑ p, X p ^ 2) fun m => (pP α ν).coeff m.1

variable {α ν}

noncomputable def eI (x : α × ν → ℝ) : Option (pP α ν).support → ℝ := fun o => aeval x (inv α ν o)

theorem eI_cont : Continuous (eI : (α × ν → ℝ) → _) := continuous_pi fun _ => PT4.G.aeval_cont _

theorem eI_none (x : α × ν → ℝ) : eI x none = ∑ p, x p ^ 2 := by simp [eI, inv]

theorem pP_map (x : α × ν → ℝ) : map (aeval x : MvPolynomial (α × ν) ℚ →ₐ[ℚ] ℝ).toRingHom (pP α ν) = ∏ a : α, (X none - ∑ i : ν, C (x (a, i)) * X (some i)) := by
  simp [pP, map_prod, map_sum]

theorem pP_eq {x y : α × ν → ℝ} (h : eI x = eI y) : ∏ a : α, (X none - ∑ i : ν, C (x (a, i)) * X (some i) : MvPolynomial (Option ν) ℝ) = ∏ a : α, (X none - ∑ i : ν, C (y (a, i)) * X (some i)) := by
  rw [← pP_map, ← pP_map]
  ext m
  rw [coeff_map, coeff_map]
  by_cases hm : m ∈ (pP α ν).support
  · exact congrFun h (some ⟨m, hm⟩)
  · rw [notMem_support_iff.1 hm, map_zero, map_zero]

/-- equal invariants: each point of one family is a point of the other -/
theorem eI_sep {x y : α × ν → ℝ} (h : eI x = eI y) (b : α) : ∃ a, ∀ i, x (a, i) = y (b, i) := by
  classical
  have h1 := congrArg (aeval (fun o : Option ν => o.elim (∑ i, C (y (b, i)) * X i) X) : MvPolynomial (Option ν) ℝ →ₐ[ℝ] MvPolynomial ν ℝ) (pP_eq h)
  rw [map_prod, map_prod, Finset.prod_eq_zero (i := b) (f := fun a => aeval (fun o : Option ν => o.elim (∑ i, C (y (b, i)) * X i) X) (X none - ∑ i : ν, C (y (a, i)) * X (some i) : MvPolynomial (Option ν) ℝ)) (Finset.mem_univ b) (by simp [algebraMap_eq])] at h1
  obtain ⟨a, -, ha⟩ := Finset.prod_eq_zero_iff.1 h1
  refine ⟨a, fun i => ?_⟩
  have h2 := congrArg (fun p : MvPolynomial ν ℝ => p.coeff (Finsupp.single i 1)) ha
  simp [algebraMap_eq, coeff_C_mul, coeff_X, Finsupp.single_left_inj] at h2
  linarith

theorem eI_perm (x : α × ν → ℝ) (π : α ≃ α) : eI (fun p => x (π p.1, p.2)) = eI x := by
  funext o
  rcases o with _ | m
  · rw [eI_none, eI_none]
    exact Fintype.sum_equiv (π.prodCongr (Equiv.refl ν)) _ _ fun _ => rfl
  · show aeval _ ((pP α ν).coeff m.1) = aeval _ ((pP α ν).coeff m.1)
    have h : ∀ z : α × ν → ℝ, aeval z ((pP α ν).coeff m.1) = (∏ a : α, (X none - ∑ i : ν, C (z (a, i)) * X (some i) : MvPolynomial (Option ν) ℝ)).coeff m.1 := fun z => by rw [← pP_map, coeff_map]; rfl
    rw [h, h]
    exact congrArg (fun q : MvPolynomial (Option ν) ℝ => q.coeff m.1) (Equiv.prod_comp π fun a => (X none - ∑ i : ν, C (x (a, i)) * X (some i) : MvPolynomial (Option ν) ℝ))

theorem eI_proper : IsProperMap (eI : (α × ν → ℝ) → _) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨eI_cont, fun K hK => ?_⟩
  obtain ⟨B, hB⟩ := (hK.image (continuous_apply none)).bddAbove
  refine Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage eI_cont) ((Metric.isBounded_closedBall (x := (0 : α × ν → ℝ)) (r := |B| + 1)).subset fun x hx => ?_)
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro p
  have h1 : ∑ p, x p ^ 2 ≤ B := by rw [← eI_none]; exact hB ⟨_, hx, rfl⟩
  have h2 : x p ^ 2 ≤ ∑ p, x p ^ 2 := Finset.single_le_sum (f := fun p => x p ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
  rw [Real.norm_eq_abs]
  nlinarith [abs_nonneg (x p), sq_abs (x p), le_abs_self B, abs_nonneg B]

end inv

/-! ## 2. A basic set modulo a finite group of regular maps -/
theorem basic_locClosed {ν : Type} {S : Set (ν → ℝ)} (h : Basic S) : IsLocallyClosed S := by
  obtain ⟨E, P, rfl⟩ := h
  have c : ∀ f : MvPolynomial ν ℚ, Continuous fun x : ν → ℝ => aeval x f := PT4.G.aeval_cont
  have h1 : IsClosed {x : ν → ℝ | ∀ f ∈ E, aeval x f = 0} := by
    simp only [ofPred_forall]; exact isClosed_biInter fun f _ => isClosed_eq (c f) continuous_const
  have h2 : IsOpen {x : ν → ℝ | ∀ f ∈ P, 0 < aeval x f} := by
    simp only [ofPred_forall]; exact isOpen_biInter_finset fun f _ => isOpen_lt continuous_const (c f)
  exact h1.isLocallyClosed.inter h2.isLocallyClosed

theorem orbit_set {α ν : Type} [Finite α] [Finite ν] {S : Set (ν → ℝ)} (hS : Basic S) (f : α → S → S) (a1 : α) (h1 : ∀ y, f a1 y = y) (hc : ∀ a, Continuous (f a)) (hf : ∀ a n, Reg (Subtype.val : S → ν → ℝ) fun y => (f a y).1 n)
    (hp : ∀ a, ∃ π : α ≃ α, ∀ b y, f b (f a y) = f (π b) y) :
    ∃ (κ : Type) (_ : Finite κ) (T : Set (κ → ℝ)) (p : S → T), SemiAlg T ∧ IsLocallyClosed T ∧ IsQuotientMap p ∧ ∀ y y', p y = p y' ↔ ∃ a, f a y = y' := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite ν
  let j : S → (α × ν → ℝ) := fun y p => (f p.1 y).1 p.2
  have jc : Continuous j := continuous_pi fun p => (continuous_apply p.2).comp (continuous_subtype_val.comp (hc p.1))
  let q := fun y => eI (j y)
  have qc : Continuous q := eI_cont.comp jc
  -- a limit of points j z whose part a1 is in S
  have lim : ∀ (Z : Set S), IsClosed Z → ∀ x ∈ _root_.closure (j '' Z), (fun n => x (a1, n)) ∈ S → ∃ s ∈ Z, x = j s := fun Z hZ x hx hs => by
    obtain ⟨U, hU, hx⟩ := mem_closure_iff_ultrafilter.1 hx
    obtain ⟨W, rfl⟩ : ∃ W : Ultrafilter S, W.map j = U := by
      have : j '' univ ∈ U := Filter.mem_of_superset hU (image_mono (subset_univ _))
      exact ⟨Ultrafilter.ofComapInfPrincipal this, Ultrafilter.ofComapInfPrincipal_eq_of_map this⟩
    let s : S := ⟨_, hs⟩
    have h2 : Filter.Tendsto j W (𝓝 x) := hx
    have h3 : Filter.Tendsto id (W : Filter S) (𝓝 s) := by
      rw [tendsto_subtype_rng]
      refine tendsto_pi_nhds.2 fun n => ?_
      have := (tendsto_pi_nhds.1 h2) (a1, n)
      simpa [j, h1] using this
    have h4 : x = j s := tendsto_nhds_unique h2 ((jc.tendsto s).comp h3)
    refine ⟨s, ?_, h4⟩
    obtain ⟨z0, hz0, e0⟩ := Ultrafilter.nonempty_of_mem hU |>.imp fun _ h => h
    have hW : Z ∈ W := by
      have h5 : j ⁻¹' (j '' Z) ∈ W := hU
      have inj : Function.Injective j := fun y y' h => by
        apply Subtype.ext; funext n
        have := congrFun h (a1, n)
        simpa [j, h1] using this
      rwa [preimage_image_eq _ inj] at h5
    exact hZ.mem_of_tendsto h3 hW
  have sep : ∀ (x : α × ν → ℝ) y, eI x = q y → (fun n => x (a1, n)) ∈ S := fun x y h => by
    obtain ⟨a, ha⟩ := eI_sep (x := j y) (y := x) h.symm a1
    have : (fun n => x (a1, n)) = (f a y).1 := funext fun n => (ha n).symm
    rw [this]; exact (f a y).2
  have ker : ∀ y y', q y = q y' ↔ ∃ a, f a y = y' := fun y y' => by
    constructor
    · intro h
      obtain ⟨a, ha⟩ := eI_sep (x := j y) (y := j y') h a1
      refine ⟨a, Subtype.ext (funext fun n => ?_)⟩
      have := ha n
      simpa [j, h1] using this
    · rintro ⟨a, rfl⟩
      obtain ⟨π, hπ⟩ := hp a
      have : j (f a y) = fun p => j y (π p.1, p.2) := funext fun p => by simp [j, hπ]
      show _ = eI (j (f a y))
      rw [this, eI_perm]
  have hT : SemiAlg (range q) := by
    have hr : ∀ o, Reg (Subtype.val : S → ν → ℝ) fun y => q y o := fun o =>
      PT4.G.Reg.comp' (co' := fun x : α × ν → ℝ => x) (m := j) (fun p => hf p.1 p.2) (f := fun x => aeval x (inv α ν o)) ⟨inv α ν o, 1, fun x => by simp⟩
    choose P Q hPQ using hr
    have := PT4.Sa.image_quot (ν := Option (pP α ν).support) (PT4.Sa.Basic.sa hS) P Q fun y hy i => (hPQ i ⟨y, hy⟩).1
    convert this using 1
    ext v
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨y.1, y.2, fun i => (hPQ i y).2⟩
    · rintro ⟨y, hy, h⟩; exact ⟨⟨y, hy⟩, funext fun i => ((hPQ i ⟨y, hy⟩).2).trans (h i).symm⟩
  refine ⟨_, inferInstance, range q, rangeFactorization q, hT, ?_, ?_, fun y y' => ?_⟩
  · -- locally closed
    obtain ⟨W, F, hW, hF, hWF⟩ := basic_locClosed hS
    let D := _root_.closure (j '' univ) ∩ {x | (fun n => x (a1, n)) ∉ W}
    have cD : IsClosed D := isClosed_closure.inter (IsClosed.preimage (f := fun x : α × ν → ℝ => fun n => x (a1, n)) (continuous_pi fun n => continuous_apply (a1, n)) hW.isClosed_compl)
    have e : range q = eI '' _root_.closure (j '' univ) ∩ (eI '' D)ᶜ := by
      ext t
      constructor
      · rintro ⟨y, rfl⟩
        refine ⟨⟨j y, subset_closure ⟨y, trivial, rfl⟩, rfl⟩, ?_⟩
        rintro ⟨x, ⟨-, hx⟩, h⟩
        have := sep x y h
        rw [hWF] at this
        exact hx this.1
      · rintro ⟨⟨x, hx, rfl⟩, h⟩
        have h2 : (fun n => x (a1, n)) ∈ W := by
          by_contra h3; exact h ⟨x, ⟨hx, h3⟩, rfl⟩
        have h3 : (fun n => x (a1, n)) ∈ F := by
          have c1 : IsClosed {x : α × ν → ℝ | (fun n => x (a1, n)) ∈ F} := hF.preimage (continuous_pi fun n => continuous_apply (a1, n))
          refine (closure_minimal ?_ c1) hx
          rintro _ ⟨y, -, rfl⟩
          have h4 : (fun n => j y (a1, n)) = y.1 := funext fun n => by simp [j, h1]
          show (fun n => j y (a1, n)) ∈ F
          rw [h4]; exact (hWF ▸ y.2 : y.1 ∈ W ∩ F).2
        obtain ⟨s, -, rfl⟩ := lim univ isClosed_univ x hx (by rw [hWF]; exact ⟨h2, h3⟩)
        exact ⟨s, rfl⟩
    rw [e]
    exact (eI_proper.isClosedMap _ isClosed_closure).isLocallyClosed.inter (eI_proper.isClosedMap _ cD).isOpen_compl.isLocallyClosed
  · have hcl : IsClosedMap (rangeFactorization q) := fun Z hZ => by
      have e : rangeFactorization q '' Z = Subtype.val ⁻¹' (eI '' _root_.closure (j '' Z)) := by
        ext t
        constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨j y, subset_closure ⟨y, hy, rfl⟩, rfl⟩
        · rintro ⟨x, hx, h⟩
          obtain ⟨_, y, rfl⟩ := t
          obtain ⟨s, hs, rfl⟩ := lim Z hZ x hx (sep x y h)
          exact ⟨s, hs, Subtype.ext h⟩
      rw [e]
      exact (eI_proper.isClosedMap _ isClosed_closure).preimage continuous_subtype_val
    exact hcl.isQuotientMap (qc.subtype_mk _) rangeFactorization_surjective
  · rw [← ker]; exact Subtype.ext_iff

end PT4.Cor
