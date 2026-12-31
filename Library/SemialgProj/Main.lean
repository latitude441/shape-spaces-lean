/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SemialgProj.Def
public import Library.SemialgProj.Qeb

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

PART 2, the theorem of Tarski and Seidenberg over ℚ: a projection of a semialgebraic set over ℚ is semialgebraic over ℚ.

One coordinate (`exists_opt`): let the signs of finitely many c in ℚ[x][t] decide membership in S. The ported theorem gives finitely many e in ℚ[x] so that: if x and y give the same signs to all e, then for each real t there is a real s so that c(x, t) and c(y, s) have the same signs for all c. So the signs of the e decide whether some (x, t) is in S. By `sa_iff_det` the projection is semialgebraic. Finitely many coordinates: induction. An image under quotients of polynomials without pole: take the graph z · q(y) = p(y), y in S, and project.

=== STATEMENTS
* image_quot : The image under polynomial quotients over ℚ
* range_reg : The range of a regular map on a basic set
-/

/-! # Semialg proj

An extract: this file holds only a part of the declarations of a larger file. -/

open MvPolynomial

namespace PT4.Sa

open PT4.G (Basic Reg)

open Papers.arxiv_2610_14975.LinearStochastic

variable {ν μ : Type}

theorem eval_opt (p : MvPolynomial (Option ν) ℚ) (v : ν → ℝ) (t : ℝ) :
    (optionEquivLeft ℚ ν p).eval₂ ((aeval v : MvPolynomial ν ℚ →ₐ[ℚ] ℝ) : MvPolynomial ν ℚ →+* ℝ) t = aeval (fun o : Option ν => o.elim t v) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

/-- ONE COORDINATE -/
theorem exists_opt {S : Set (Option ν → ℝ)} (h : SemiAlg S) : SemiAlg {v : ν → ℝ | ∃ t : ℝ, (fun o : Option ν => o.elim t v) ∈ S} := by
  classical
  obtain ⟨C, hC⟩ := sa_det h
  refine det_sa (C := (RealQERecursiveProjection.projectionCoefficients (C.toList.map (optionEquivLeft ℚ ν))).toFinset) fun x y k => ?_
  rintro ⟨t, ht⟩
  obtain ⟨s, hs⟩ := RealQEProjectionCorrectness.projection_sign_witness (C.toList.map (optionEquivLeft ℚ ν)) ((aeval x : MvPolynomial ν ℚ →ₐ[ℚ] ℝ) : MvPolynomial ν ℚ →+* ℝ)
    ((aeval y : MvPolynomial ν ℚ →ₐ[ℚ] ℝ) : MvPolynomial ν ℚ →+* ℝ) (fun c hc => k c (List.mem_toFinset.2 hc)) t
  refine ⟨s, hC _ _ (fun c hc => ?_) ht⟩
  have := hs _ (List.mem_map.2 ⟨c, Finset.mem_toList.2 hc, rfl⟩)
  rw [eval_opt, eval_opt] at this
  exact this

/-- finitely many coordinates -/
theorem exists_sum (κ : Type) [Finite κ] : ∀ {ν : Type} {S : Set (ν ⊕ κ → ℝ)}, SemiAlg S → SemiAlg {v : ν → ℝ | ∃ y : κ → ℝ, Sum.elim v y ∈ S} := by
  induction κ using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro ν S h
    convert ih (h.preimX (Sum.map id e.symm)) using 1
    ext v
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y ∘ e, ?_⟩
      show (fun i => Sum.elim v (y ∘ e) (Sum.map id e.symm i)) ∈ S
      convert hy using 1
      ext (i | i) <;> simp
    · rintro ⟨y, hy⟩
      refine ⟨y ∘ e.symm, ?_⟩
      have hy : (fun i => Sum.elim v y (Sum.map id e.symm i)) ∈ S := hy
      convert hy using 1
      ext (i | i) <;> simp
  | h_empty =>
    intro ν S h
    convert h.preimX (Sum.elim id PEmpty.elim) using 1
    ext v
    have e : ∀ y : PEmpty → ℝ, Sum.elim v y = fun i => v (Sum.elim id PEmpty.elim i) := fun y => by
      ext i
      rcases i with i | i
      · rfl
      · exact i.elim
    exact ⟨fun ⟨y, hy⟩ => by rwa [e y] at hy, fun h => ⟨PEmpty.elim, by rwa [e]⟩⟩
  | @h_option κ _ ih =>
    intro ν S h
    let f : ν ⊕ Option κ → Option (ν ⊕ κ) := Sum.elim (fun i => some (Sum.inl i)) fun o => o.elim none fun k => some (Sum.inr k)
    convert ih (exists_opt (h.preimX f)) using 1
    ext v
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨fun k => y (some k), y none, ?_⟩
      show (fun i => _) ∈ S
      convert hy using 1
      ext (i | _ | i) <;> rfl
    · rintro ⟨y, t, hy⟩
      refine ⟨fun o => o.elim t y, ?_⟩
      have hy : (fun i => (f i).elim t (Sum.elim v y)) ∈ S := hy
      convert hy using 1
      ext (i | _ | i) <;> rfl

/-- the image under polynomial quotients over ℚ -/
theorem image_quot [Finite ν] [Finite μ] {S : Set (μ → ℝ)} (h : SemiAlg S) (p q : ν → MvPolynomial μ ℚ) (hq : ∀ y ∈ S, ∀ i, aeval y (q i) ≠ 0) :
    SemiAlg {v : ν → ℝ | ∃ y ∈ S, ∀ i, v i = aeval y (p i) / aeval y (q i)} := by
  have h1 : SemiAlg ({x : ν ⊕ μ → ℝ | (fun i => x (Sum.inr i)) ∈ S} ∩ ⋂ i : ν, {x : ν ⊕ μ → ℝ | aeval x (X (Sum.inl i) * rename Sum.inr (q i) - rename Sum.inr (p i) : MvPolynomial (ν ⊕ μ) ℚ) = 0}) :=
    (h.preimX Sum.inr).inter (SemiAlg.iInter fun i => sa_zero _)
  convert exists_sum μ h1 using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, map_sub, map_mul, aeval_X, aeval_rename, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inr, sub_eq_zero]
  refine exists_congr fun y => and_congr_right fun hy => forall_congr' fun i => ?_
  rw [eq_div_iff (hq y hy i)]

/-- the range of a regular map on a basic set -/
theorem range_reg [Finite ν] [Finite μ] {S : Set (μ → ℝ)} (h : SemiAlg S) (G : S → ν → ℝ) (hG : ∀ i, Reg (Subtype.val : S → μ → ℝ) fun y => G y i) : SemiAlg (Set.range G) := by
  choose p q hpq using hG
  convert image_quot h p q (fun y hy i => (hpq i ⟨y, hy⟩).1) using 1
  ext v
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨y.1, y.2, fun i => (hpq i y).2⟩
  · rintro ⟨y, hy, h⟩; exact ⟨⟨y, hy⟩, funext fun i => ((hpq i ⟨y, hy⟩).2).trans (h i).symm⟩

end PT4.Sa
