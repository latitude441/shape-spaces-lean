/-
Copyright (c) 2026 Yu Wang and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Changes: Copyright (c) 2026 W. J. Cahill.

Third-party file (Section 4 (b) of the licence: it is a changed copy).
Source: github.com/google-deepmind/formal-papers-2026, folder arxiv/2610.14975/Papers/arxiv_2610_14975/LinearStochastic, commit 323bbda9bfb64f20e1ae0644f2d8414d417c4d35,
the files RealQEFiniteCells, RealQESignCells, RealQEPseudoDivision, RealQECutTransport, RealQEProjection, RealQERecursiveProjection.
Changed: the files are joined into one file, only the declarations that are used are kept, the module keywords are removed, the import lines are new, one case name is changed, and
comments are added.

Attribution in the source: adapted from Qi Lü and Yu Wang, "A Unified Kalman-Type Classification of Controllability for Linear Stochastic Systems", arXiv:2610.14975v2,
https://arxiv.org/abs/2610.14975v2. Copyright (c) 2026 Qi Lü and Yu Wang. The paper is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/) and is provided without
warranties. The mathematical statements and proofs are expressed in Lean 4.
-/
module

public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.CountableDenseLinearOrder
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.CancelLeads
public import Mathlib.Algebra.Polynomial.EraseLead
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Order.Hom.Set
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Multiset.DershowitzManna
public import Mathlib.Data.Finset.Max

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The sign diagram of a finite family of polynomials in one variable is determined by the signs of finitely many coefficients (Cohen-Hormander).

Take a member P of the largest degree in the variable. Replace it by its derivative, the pseudo-remainders of P by the other members and its tail without the leading term (`lowerFamily`); this ends (Dershowitz-Manna order of the degrees). `projectionCoefficients` = the leading coefficients that are met. If two specializations f, g of the coefficients give the same signs to all of them, then the sign diagram of the lower family is the same for f and g; at a root of a lower member the sign of P is the sign of a pseudo-remainder (times a known sign); between two such roots P is monotone; so the diagram of P is the same also (`projection_sign_table`).

Notes on the statements. R is ANY commutative ring and f, g : R ->+* the reals are any ring maps. So the theorem can be used with R = polynomials over the rationals.

=== STATEMENTS
* SameSign, SignTableEquivalence, exists_pseudodivision, projectionCoefficients : Tools for finite lists of real polynomials in one variable: the ordered list of all their real roots cuts the line into points and gaps, and on each of them each polynomial has one sign. `SignTableEquivalence ps qs`: an order isomorphism of the two sets of roots under which all signs agree. Division with remainder without a division by the leading coefficient (`exists_pseudodivision`), over any commutative ring. For a finite list qs of polynomials in one variable over a commutative ring, `projectionCoefficients qs` is a finite list of elements of the ring, defined by a recursion that ends.
* sameSign_of_no_roots : No-root connected cells have a constant real sign, proved by the intermediate value theorem.
* gap_signs : Every polynomial in the input list has constant sign throughout each gap.
* strictMonoOn_cell : Positive derivative signs on an open cell imply strict monotonicity up to both endpoints.
* increasing_cell_root_signs : Once the unique root is inserted, signs on its two adjacent subcells are forced.
* increasing_cell_trichotomy : No unproved sign-table oracle is used.
* positive_infinity_signs : The sign at positive infinity is fixed by the actual leading coefficient.
* exists_even_pseudodivision : An even scaling exponent makes every nondegenerate real specialization positive.
* exists_sign_preserving_remainder : It is not provided as an assumed oracle. Its identities hold simultaneously for every real specialization of every parameter coefficient.
* exists_position : Every open gap and every cut point has a corresponding real position.
* lt_of_separator : An old cut between two refined points forces the same strict order after transport.
* refineOrderIso_position : The assembled order isomorphism satisfies the original local correspondence.
* same_position_signs : The exact root cuts determine constant signs on every position class, including singleton cut points and all unbounded gaps.
* polynomial_roots_separated : Distinct roots of the new polynomial are separated by actual derivative roots (Rolle). Thus adding its roots contributes at most one point per old gap.
* branchClosure_degree_le : Every branch stays below the initial divisor degree.
* branchClosure_tail_degree_lt : This is the degree invariant needed by a later maximum-degree sign-table recursion.
* branchClosure_closed : The closure includes the true polynomial required in either leading-coefficient branch.
* map_eraseLead_of_leading_zero : The zero-leading branch preserves the complete specialized polynomial, not only its value at a particular proposed root.
* branchClosure_specialization : Every nonzero real specialization has a member of the finite symbolic closure with exactly the same specialized polynomial and a nonvanishing symbolic leading coefficient.
* derivative_mem_lowerFamily : Every removed polynomial has its original derivative in the recursive input.
* lowerFamily_closed : The recursive input is closed under the two operations needed at every nonconstant boundary polynomial, including boundaries added by the recursion.
* branchClosure_contained : Closure is transitive: all descendants of an already retained boundary remain in the same recursive family.
* projectionCoefficients_induction : Exact induction rule for proving a semantic invariant of the concrete coefficient recursion. The high-degree semantic step must still be proved by its caller.
* leadingCoeff_mem_projectionCoefficients : Every input leading coefficient is explicitly tested by the finite recursion.
* coeff_mem_projectionCoefficients : In fact every nonzero symbolic coefficient is tested: erasing a vanished leading term cannot lose any later degree or sign branch.
-/

/-! # Semialg proj: qea

An extract: this file holds only a part of the declarations of a larger file. -/

namespace Papers.arxiv_2610_14975

section

open _root_.Set

noncomputable section

namespace LinearStochastic.RealQEFiniteCells

open Polynomial Set

/-- Zero and positivity determine all three real signs. -/
def SameSign (x y : ℝ) : Prop := (x = 0 ↔ y = 0) ∧ (0 < x ↔ 0 < y)

@[refl] theorem SameSign.refl (x : ℝ) : SameSign x x := ⟨Iff.rfl,Iff.rfl⟩

theorem SameSign.symm {x y : ℝ} (h : SameSign x y) : SameSign y x := ⟨h.1.symm,h.2.symm⟩

theorem SameSign.trans {x y z : ℝ} (h : SameSign x y) (k : SameSign y z) : SameSign x z :=
  ⟨h.1.trans k.1,h.2.trans k.2⟩

theorem SameSign.neg_iff {x y : ℝ} (h : SameSign x y) : x < 0 ↔ y < 0 := by
  constructor <;> intro hn
  · by_contra hy
    have hnon : 0 ≤ y := le_of_not_gt hy
    rcases hnon.eq_or_lt with hz | hp
    · have := h.1.mpr hz.symm
      linarith
    · have := h.2.mpr hp
      linarith
  · by_contra hx
    have hnon : 0 ≤ x := le_of_not_gt hx
    rcases hnon.eq_or_lt with hz | hp
    · have := h.1.mp hz.symm
      linarith
    · have := h.2.mp hp
      linarith

theorem SameSign.neg {x y : ℝ} (h : SameSign x y) : SameSign (-x) (-y) := by
  constructor
  · simpa only [neg_eq_zero] using h.1
  · simpa only [neg_pos] using h.neg_iff

theorem SameSign.mul_left {x y : ℝ} (h : SameSign x y) (c : ℝ) : SameSign (c*x) (c*y) := by
  constructor
  · simp only [mul_eq_zero]
    exact or_congr Iff.rfl h.1
  · simp only [mul_pos_iff]
    exact or_congr (and_congr Iff.rfl h.2) (and_congr Iff.rfl h.neg_iff)

/-- The finite cut set contains every root of every nonzero input polynomial. -/
def rootCuts (qs : List ℝ[X]) : Finset ℝ := by
  classical
  exact qs.toFinset.biUnion (fun P => P.roots.toFinset)

theorem mem_rootCuts (qs : List ℝ[X]) (x : ℝ) :
    x ∈ rootCuts qs ↔ ∃ P ∈ qs, P ≠ 0 ∧ P.eval x = 0 := by
  classical
  simp only [rootCuts,Finset.mem_biUnion,List.mem_toFinset,Multiset.mem_toFinset,
    Polynomial.mem_roots',Polynomial.IsRoot]

/-- A gap is specified by the subset of cuts to its left. Empty candidates are
allowed, so all gaps are indexed by the finite powerset of the actual cuts. -/
def gap (cuts lower : Finset ℝ) : Set ℝ :=
  {x | (∀ r ∈ lower, r < x) ∧ ∀ r ∈ cuts \ lower, x < r}

theorem gap_ordConnected (cuts lower : Finset ℝ) : (gap cuts lower).OrdConnected := by
  apply Set.ordConnected_iff.mpr
  intro x hx y hy hxy z hz
  exact ⟨fun r hr => (hx.1 r hr).trans_le hz.1,
    fun r hr => hz.2.trans_lt (hy.2 r hr)⟩

theorem gap_disjoint_cuts (cuts lower : Finset ℝ) (x : ℝ) (hx : x ∈ gap cuts lower) :
    x ∉ cuts := by
  classical
  intro hcut
  by_cases hl : x ∈ lower
  · exact (hx.1 x hl).false
  · exact (hx.2 x (Finset.mem_sdiff.mpr ⟨hcut,hl⟩)).false

theorem noncut_mem_gap (cuts : Finset ℝ) (x : ℝ) (hx : x ∉ cuts) :
    x ∈ gap cuts (cuts.filter (fun r => r < x)) := by
  classical
  constructor
  · intro r hr
    exact (Finset.mem_filter.mp hr).2
  · intro r hr
    obtain ⟨hcut,hn⟩ := Finset.mem_sdiff.mp hr
    have hnlt : ¬ r < x := by intro h; exact hn (Finset.mem_filter.mpr ⟨hcut,h⟩)
    exact lt_of_le_of_ne (le_of_not_gt hnlt) (by intro h; subst r; exact hx hcut)

/-- No-root connected cells have a constant real sign, proved by the intermediate value theorem. -/
theorem sameSign_of_no_roots (P : ℝ[X]) (s : Set ℝ) (hs : IsPreconnected s)
    (hz : ∀ x ∈ s, P.eval x ≠ 0) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    SameSign (P.eval x) (P.eval y) := by
  constructor
  · simp [hz x hx,hz y hy]
  · constructor
    · intro hxp
      by_contra hyp
      have hyn : P.eval y < 0 := lt_of_le_of_ne (le_of_not_gt hyp) (hz y hy)
      obtain ⟨z,hzmem,hroot⟩ := hs.intermediate_value hy hx P.continuous.continuousOn
        (show 0 ∈ Icc (P.eval y) (P.eval x) from ⟨hyn.le,hxp.le⟩)
      exact hz z hzmem hroot
    · intro hyp
      by_contra hxp
      have hxn : P.eval x < 0 := lt_of_le_of_ne (le_of_not_gt hxp) (hz x hx)
      obtain ⟨z,hzmem,hroot⟩ := hs.intermediate_value hx hy P.continuous.continuousOn
        (show 0 ∈ Icc (P.eval x) (P.eval y) from ⟨hxn.le,hyp.le⟩)
      exact hz z hzmem hroot

/-- Every polynomial in the input list has constant sign throughout each gap. -/
theorem gap_signs (qs : List ℝ[X]) (lower : Finset ℝ) (P : ℝ[X]) (hP : P ∈ qs)
    {x y : ℝ} (hx : x ∈ gap (rootCuts qs) lower) (hy : y ∈ gap (rootCuts qs) lower) :
    SameSign (P.eval x) (P.eval y) := by
  by_cases hzero : P = 0
  · subst P
    simpa only [Polynomial.eval_zero] using SameSign.refl 0
  · apply sameSign_of_no_roots P _ (gap_ordConnected _ _).isPreconnected _ hx hy
    intro z hz hroot
    exact gap_disjoint_cuts _ _ z hz ((mem_rootCuts qs z).mpr ⟨P,hP,hzero,hroot⟩)

end LinearStochastic.RealQEFiniteCells

end

end

end Papers.arxiv_2610_14975

namespace Papers.arxiv_2610_14975

section

open _root_.Set

noncomputable section

namespace LinearStochastic.RealQESignCells

open Polynomial Set

/-- Positive derivative signs on an open cell imply strict monotonicity up to both endpoints. -/
theorem strictMonoOn_cell (P : ℝ[X]) (a b : ℝ)
    (hd : ∀ x ∈ Ioo a b, 0 < P.derivative.eval x) : StrictMonoOn P.eval (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) P.continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  simpa only [Polynomial.deriv] using hd x hx

theorem increasing_cell_root_iff (P : ℝ[X]) (a b : ℝ) (hab : a < b)
    (hd : ∀ x ∈ Ioo a b, 0 < P.derivative.eval x) :
    (∃! x, x ∈ Ioo a b ∧ P.eval x = 0) ↔ P.eval a < 0 ∧ 0 < P.eval b := by
  have hm := strictMonoOn_cell P a b hd
  constructor
  · rintro ⟨x,⟨hx,hz⟩,_⟩
    constructor
    · have h := hm (left_mem_Icc.mpr hab.le) ⟨hx.1.le,hx.2.le⟩ hx.1
      simpa only [hz] using h
    · have h := hm ⟨hx.1.le,hx.2.le⟩ (right_mem_Icc.mpr hab.le) hx.2
      simpa only [hz] using h
  · rintro ⟨ha,hb⟩
    obtain ⟨x,hx,hz⟩ := intermediate_value_Icc hab.le P.continuous.continuousOn
      (show 0 ∈ Icc (P.eval a) (P.eval b) from ⟨ha.le,hb.le⟩)
    have hax : a < x := lt_of_le_of_ne hx.1 (by intro h; subst x; linarith)
    have hxb : x < b := lt_of_le_of_ne hx.2 (by intro h; subst x; linarith)
    refine ⟨x,⟨⟨hax,hxb⟩,hz⟩,?_⟩
    intro y hy
    exact hm.injOn ⟨hy.1.1.le,hy.1.2.le⟩ hx (hy.2.trans hz.symm)

/-- Once the unique root is inserted, signs on its two adjacent subcells are forced. -/
theorem increasing_cell_root_signs (P : ℝ[X]) (a b r : ℝ)
    (hd : ∀ x ∈ Ioo a b, 0 < P.derivative.eval x)
    (hr : r ∈ Ioo a b) (hroot : P.eval r = 0) :
    (∀ x ∈ Ioo a r, P.eval x < 0) ∧ (∀ x ∈ Ioo r b, 0 < P.eval x) := by
  have hm := strictMonoOn_cell P a b hd
  constructor
  · intro x hx
    have h := hm ⟨hx.1.le,(hx.2.trans hr.2).le⟩ ⟨hr.1.le,hr.2.le⟩ hx.2
    simpa only [hroot] using h
  · intro x hx
    have h := hm ⟨hr.1.le,hr.2.le⟩ ⟨(hr.1.trans hx.1).le,hx.2.le⟩ hx.1
    simpa only [hroot] using h

/-- No unproved sign-table oracle is used. -/
theorem increasing_cell_trichotomy (P : ℝ[X]) (a b : ℝ) (hab : a < b)
    (hd : ∀ x ∈ Ioo a b, 0 < P.derivative.eval x) :
    (0 ≤ P.eval a ∧ ∀ x ∈ Ioo a b, 0 < P.eval x) ∨
    (P.eval b ≤ 0 ∧ ∀ x ∈ Ioo a b, P.eval x < 0) ∨
    (P.eval a < 0 ∧ 0 < P.eval b ∧
      ∃ r ∈ Ioo a b, P.eval r = 0 ∧
        (∀ x ∈ Ioo a r, P.eval x < 0) ∧
        (∀ x ∈ Ioo r b, 0 < P.eval x) ∧
        (∀ x ∈ Ioo a b, P.eval x = 0 → x = r)) := by
  have hm := strictMonoOn_cell P a b hd
  by_cases ha : 0 ≤ P.eval a
  · left
    refine ⟨ha,?_⟩
    intro x hx
    exact ha.trans_lt (hm (left_mem_Icc.mpr hab.le) ⟨hx.1.le,hx.2.le⟩ hx.1)
  · right
    by_cases hb : P.eval b ≤ 0
    · left
      refine ⟨hb,?_⟩
      intro x hx
      exact (hm ⟨hx.1.le,hx.2.le⟩ (right_mem_Icc.mpr hab.le) hx.2).trans_le hb
    · right
      have ha' : P.eval a < 0 := lt_of_not_ge ha
      have hb' : 0 < P.eval b := lt_of_not_ge hb
      obtain ⟨r,⟨hr,hroot⟩,hunique⟩ := (increasing_cell_root_iff P a b hab hd).mpr ⟨ha',hb'⟩
      obtain ⟨hl,hright⟩ := increasing_cell_root_signs P a b r hd hr hroot
      exact ⟨ha',hb',r,hr,hroot,hl,hright,fun x hx hz => hunique x ⟨hx,hz⟩⟩

/-- The sign at positive infinity is fixed by the actual leading coefficient. -/
theorem positive_infinity_signs (P : ℝ[X]) :
    ∀ᶠ x in Filter.atTop, (P.eval x = 0 ↔ P = 0) ∧
      (0 < P.eval x ↔ 0 < P.leadingCoeff) := by
  by_cases hP : P = 0
  · subst P
    simp
  have hl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  rcases lt_or_gt_of_ne hl with hl | hl
  · have h := P.isEquivalent_atTop_lead.eventually_neg (by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      exact mul_neg_of_neg_of_pos hl (pow_pos hx _))
    filter_upwards [h] with x hx
    simp [ne_of_lt hx, hP, not_lt_of_gt hx, not_lt_of_gt hl]
  · have h := P.isEquivalent_atTop_lead.eventually_pos (by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      exact mul_pos hl (pow_pos hx _))
    filter_upwards [h] with x hx
    simp [ne_of_gt hx, hP, hx, hl]

end LinearStochastic.RealQESignCells

end

end

end Papers.arxiv_2610_14975

namespace Papers.arxiv_2610_14975

section

noncomputable section

namespace LinearStochastic.RealQEPseudoDivision

open Polynomial

variable {R : Type*} [CommRing R]

/-- Repeated actual leading-term cancellation produces a polynomial identity and
a strictly smaller remainder, without dividing by the leading coefficient. -/
theorem exists_pseudodivision (P Q : R[X]) (hQ : Q ≠ 0) :
    ∃ (k : ℕ) (S T : R[X]),
      (C Q.leadingCoeff)^k * P = Q*S + T ∧ T.degree < Q.degree := by
  by_cases hqd : Q.natDegree = 0
  · have he : C Q.leadingCoeff = Q := by
      simpa only [leadingCoeff, hqd] using (eq_C_of_natDegree_eq_zero hqd).symm
    refine ⟨1,P,0,by simp [he],?_⟩
    simpa only [degree_zero, bot_lt_iff_ne_bot, ne_eq, degree_eq_bot] using hQ
  · induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
    | h n ih =>
      by_cases hsmall : P.degree < Q.degree
      · exact ⟨0,0,P,by simp,hsmall⟩
      · have hqp : Q.natDegree ≤ P.natDegree :=
          natDegree_le_natDegree (le_of_not_gt hsmall)
        have hpos : 0 < P.natDegree := lt_of_lt_of_le (Nat.pos_of_ne_zero hqd) hqp
        have hdrop : (Q.cancelLeads P).natDegree < n := by
          rw [← hn]
          exact natDegree_cancelLeads_lt_of_natDegree_le_natDegree hqp hpos
        obtain ⟨k,S,T,he,hT⟩ := ih _ hdrop (Q.cancelLeads P) rfl
        let L := C P.leadingCoeff * X^(P.natDegree-Q.natDegree)
        refine ⟨k+1,S+(C Q.leadingCoeff)^k*L,T,?_,hT⟩
        calc
          (C Q.leadingCoeff)^(k+1)*P =
              (C Q.leadingCoeff)^k*(Q.cancelLeads P) +
                Q*((C Q.leadingCoeff)^k*L) := by
            simp only [Polynomial.cancelLeads, Nat.sub_eq_zero_of_le hqp,
              pow_zero, mul_one, pow_succ, L]
            ring
          _ = Q*S + T + Q*((C Q.leadingCoeff)^k*L) := by rw [he]
          _ = Q*(S+(C Q.leadingCoeff)^k*L)+T := by ring

/-- An even scaling exponent makes every nondegenerate real specialization positive. -/
theorem exists_even_pseudodivision (P Q : R[X]) (hQ : Q ≠ 0) :
    ∃ (k : ℕ) (S T : R[X]),
      (C Q.leadingCoeff)^(2*k) * P = Q*S + T ∧ T.degree < Q.degree := by
  obtain ⟨k,S,T,he,hT⟩ := exists_pseudodivision P Q hQ
  refine ⟨k,(C Q.leadingCoeff)^k*S,(C Q.leadingCoeff)^k*T,?_,?_⟩
  · calc
      (C Q.leadingCoeff)^(2*k)*P = (C Q.leadingCoeff)^k*((C Q.leadingCoeff)^k*P) := by
        rw [two_mul, pow_add]
        ring
      _ = (C Q.leadingCoeff)^k*(Q*S+T) := by rw [he]
      _ = Q*((C Q.leadingCoeff)^k*S)+(C Q.leadingCoeff)^k*T := by ring
  · rw [← map_pow]
    rw [← smul_eq_C_mul]
    exact (degree_smul_le _ _).trans_lt hT

theorem evaluate_even_remainder (P Q S T : R[X]) (k : ℕ)
    (hid : (C Q.leadingCoeff) ^ (2 * k) * P = Q * S + T)
    (f : R →+* ℝ) (x : ℝ) (hroot : Q.eval₂ f x = 0) :
    (f Q.leadingCoeff)^(2*k)*P.eval₂ f x = T.eval₂ f x := by
  have h := congrArg (Polynomial.eval₂ f x) hid
  simpa [Polynomial.eval₂_mul, Polynomial.eval₂_pow, hroot] using h

theorem signs_of_even_remainder (P Q S T : R[X]) (k : ℕ)
    (hid : (C Q.leadingCoeff) ^ (2 * k) * P = Q * S + T)
    (f : R →+* ℝ) (x : ℝ) (hroot : Q.eval₂ f x = 0)
    (hlead : f Q.leadingCoeff ≠ 0) :
    (P.eval₂ f x = 0 ↔ T.eval₂ f x = 0) ∧
      (0 < P.eval₂ f x ↔ 0 < T.eval₂ f x) := by
  have he := evaluate_even_remainder P Q S T k hid f x hroot
  have hp : 0 < (f Q.leadingCoeff)^(2*k) := by
    rw [pow_mul]
    exact pow_pos (sq_pos_of_ne_zero hlead) _
  rw [← he]
  exact ⟨(mul_eq_zero_iff_left hp.ne').symm, (mul_pos_iff_of_pos_left hp).symm⟩

/-- it is not
provided as an assumed oracle. Its identities hold simultaneously for every real
specialization of every parameter coefficient. -/
theorem exists_sign_preserving_remainder (P Q : R[X]) (hQ : Q ≠ 0) :
    ∃ T : R[X], T.degree < Q.degree ∧
      ∀ (f : R →+* ℝ) (x : ℝ), Q.eval₂ f x = 0 → f Q.leadingCoeff ≠ 0 →
        (P.eval₂ f x = 0 ↔ T.eval₂ f x = 0) ∧
          (0 < P.eval₂ f x ↔ 0 < T.eval₂ f x) := by
  obtain ⟨k,S,T,hid,hT⟩ := exists_even_pseudodivision P Q hQ
  exact ⟨T,hT,fun f x hroot hlead => signs_of_even_remainder P Q S T k hid f x hroot hlead⟩

end LinearStochastic.RealQEPseudoDivision

end

end

end Papers.arxiv_2610_14975

namespace Papers.arxiv_2610_14975

section

open _root_.Set

noncomputable section

namespace LinearStochastic.RealQECutTransport

open Set Polynomial RealQEFiniteCells

/-- Corresponding positions relative to an ordered pair of finite cut sets. -/
def Position {C D : Finset ℝ} (e : C ≃o D) (x y : ℝ) : Prop :=
  ∀ c : C, ((c : ℝ) < x ↔ (e c : ℝ) < y) ∧ (x < (c : ℝ) ↔ y < (e c : ℝ))

theorem Position.symm {C D : Finset ℝ} {e : C ≃o D} {x y : ℝ}
    (h : Position e x y) : Position e.symm y x := by
  intro d
  have hd := h (e.symm d)
  constructor
  · simpa only [e.apply_symm_apply] using hd.1.symm
  · simpa only [e.apply_symm_apply] using hd.2.symm

theorem Position.point {C D : Finset ℝ} (e : C ≃o D) (c : C) :
    Position e c (e c) := by
  intro d
  exact ⟨e.lt_iff_lt.symm,e.lt_iff_lt.symm⟩

theorem Position.eq_of_eq_cut {C D : Finset ℝ} {e : C ≃o D} {x y : ℝ}
    (h : Position e x y) (c : C) (hx : x = c) : y = (e c : ℝ) := by
  have hleft : ¬ (e c : ℝ) < y := by
    rw [← (h c).1,← hx]
    exact lt_irrefl x
  have hright : ¬ y < (e c : ℝ) := by
    rw [← (h c).2,← hx]
    exact lt_irrefl x
  exact le_antisymm (le_of_not_gt hleft) (le_of_not_gt hright)

/-- Every open gap and every cut point has a corresponding real position. -/
theorem exists_position {C D : Finset ℝ} (e : C ≃o D) (x : ℝ) :
    ∃ y, Position e x y := by
  classical
  by_cases hx : x ∈ C
  · exact ⟨e ⟨x,hx⟩,Position.point e ⟨x,hx⟩⟩
  · let lo : Finset ℝ := (C.attach.filter (fun c : C => (c : ℝ) < x)).image (fun c : C => (e c : ℝ))
    let hi : Finset ℝ := (C.attach.filter (fun c : C => x < (c : ℝ))).image (fun c : C => (e c : ℝ))
    have hcross : ∀ r ∈ lo, ∀ s ∈ hi, r < s := by
      intro r hr s hs
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hs
      exact e.strictMono ((Finset.mem_filter.mp hc).2.trans (Finset.mem_filter.mp hd).2)
    obtain ⟨y,hlo,hhi⟩ := Order.exists_between_finsets lo hi hcross
    refine ⟨y,?_⟩
    intro c
    rcases lt_trichotomy (c : ℝ) x with hc | hc | hc
    · have he : (e c : ℝ) < y := hlo _ (Finset.mem_image.mpr
        ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hc⟩,rfl⟩)
      exact ⟨iff_of_true hc he,iff_of_false (not_lt_of_gt hc) (not_lt_of_gt he)⟩
    · exact False.elim (hx (hc ▸ c.2))
    · have he : y < (e c : ℝ) := hhi _ (Finset.mem_image.mpr
        ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hc⟩,rfl⟩)
      exact ⟨iff_of_false (not_lt_of_gt hc) (not_lt_of_gt he),iff_of_true hc he⟩

/-- An old cut between two refined points forces the same strict order after transport. -/
theorem Position.lt_of_separator {C D : Finset ℝ} {e : C ≃o D} {x x' y y' : ℝ}
    (h : Position e x y) (h' : Position e x' y') (hxx : x < x')
    (c : C) (hxc : x ≤ c) (hcx : (c : ℝ) ≤ x') : y < y' := by
  rcases hxc.eq_or_lt with hc | hc
  · have hy := h.eq_of_eq_cut c hc
    have hcy' := (h' c).1.mp (by linarith : (c : ℝ) < x')
    simpa only [hy] using hcy'
  · have hyc := (h c).2.mp hc
    have hcy' : (e c : ℝ) ≤ y' := by
      apply le_of_not_gt
      intro he
      have hx'c := (h' c).2.mpr he
      exact not_lt_of_ge hcx hx'c
    exact hyc.trans_le hcy'

/-- A refinement is separated by old cuts when no old open cell receives more
than one new point. Polynomial derivative cuts will establish this condition. -/
def SeparatedBy (C F : Finset ℝ) : Prop :=
  ∀ x ∈ F, ∀ x' ∈ F, x < x' → ∃ c ∈ C, x ≤ c ∧ c ≤ x'

theorem Position.unique_on_refinement {C D F : Finset ℝ} {e : C ≃o D} {x y y' : ℝ}
    (hsep : SeparatedBy D F) (hy : y ∈ F) (hy' : y' ∈ F)
    (h : Position e x y) (h' : Position e x y') : y = y' := by
  apply le_antisymm
  · by_contra hn
    have hlt : y' < y := lt_of_not_ge hn
    obtain ⟨d,hd,hy'd,hdy⟩ := hsep y' hy' y hy hlt
    exact (h'.symm.lt_of_separator h.symm hlt ⟨d,hd⟩ hy'd hdy).false
  · by_contra hn
    have hlt : y < y' := lt_of_not_ge hn
    obtain ⟨d,hd,hyd,hdy'⟩ := hsep y hy y' hy' hlt
    exact (h.symm.lt_of_separator h'.symm hlt ⟨d,hd⟩ hyd hdy').false

/-- Local existence in both directions, plus separation by old cuts, assembles
into an actual order isomorphism of the refined finite cut sets. -/
def refineOrderIso {C D F G : Finset ℝ} (e : C ≃o D)
    (hF : SeparatedBy C F) (hG : SeparatedBy D G)
    (hforward : ∀ x ∈ F, ∃ y ∈ G, Position e x y)
    (hback : ∀ y ∈ G, ∃ x ∈ F, Position e x y) : F ≃o G := by
  let f : F → G := fun x =>
    ⟨Classical.choose (hforward x x.2),(Classical.choose_spec (hforward x x.2)).1⟩
  have hf : ∀ x : F, Position e x (f x) := fun x => (Classical.choose_spec (hforward x x.2)).2
  have hmono : StrictMono f := by
    intro x x' hxx
    obtain ⟨c,hc,hxc,hcx⟩ := hF x x.2 x' x'.2 hxx
    exact (hf x).lt_of_separator (hf x') hxx ⟨c,hc⟩ hxc hcx
  have hsur : Function.Surjective f := by
    intro y
    obtain ⟨x,hx,hxy⟩ := hback y y.2
    refine ⟨⟨x,hx⟩,Subtype.ext ?_⟩
    exact Position.unique_on_refinement hG (f ⟨x,hx⟩).2 y.2 (hf ⟨x,hx⟩) hxy
  exact StrictMono.orderIsoOfSurjective f hmono hsur

/-- The assembled order isomorphism satisfies the original local correspondence. -/
theorem refineOrderIso_position {C D F G : Finset ℝ} (e : C ≃o D)
    (hF : SeparatedBy C F) (hG : SeparatedBy D G)
    (hforward : ∀ x ∈ F, ∃ y ∈ G, Position e x y)
    (hback : ∀ y ∈ G, ∃ x ∈ F, Position e x y) (x : F) :
    Position e x (refineOrderIso e hF hG hforward hback x) := by
  exact (Classical.choose_spec (hforward x x.2)).2

/-- Dropping auxiliary cut points gives an actual restricted order isomorphism. -/
def restrictOrderIso {C D F G : Finset ℝ} (e : C ≃o D)
    (hF : F ⊆ C) (hG : G ⊆ D)
    (hmem : ∀ c : C, ((c : ℝ) ∈ F ↔ (e c : ℝ) ∈ G)) : F ≃o G := by
  let f : F → G := fun x => ⟨e ⟨x,hF x.2⟩,(hmem ⟨x,hF x.2⟩).mp x.2⟩
  have hmono : StrictMono f := by
    intro x y hxy
    exact e.strictMono hxy
  have hsur : Function.Surjective f := by
    intro y
    let x : C := e.symm ⟨y,hG y.2⟩
    have hx : (x : ℝ) ∈ F := (hmem x).mpr (by
      change (e (e.symm ⟨y,hG y.2⟩) : ℝ) ∈ G
      simpa only [e.apply_symm_apply] using y.2)
    refine ⟨⟨x,hx⟩,Subtype.ext ?_⟩
    change (e (e.symm ⟨y,hG y.2⟩) : ℝ) = (y : ℝ)
    exact congrArg (fun z : D => (z : ℝ)) (e.apply_symm_apply ⟨y,hG y.2⟩)
  exact StrictMono.orderIsoOfSurjective f hmono hsur

theorem Position.restrict {C D F G : Finset ℝ} {e : C ≃o D}
    (hF : F ⊆ C) (hG : G ⊆ D)
    (hmem : ∀ c : C, ((c : ℝ) ∈ F ↔ (e c : ℝ) ∈ G))
    {x y : ℝ} (h : Position e x y) : Position (restrictOrderIso e hF hG hmem) x y := by
  intro c
  exact h ⟨c,hF c.2⟩

/-- The exact root cuts determine constant signs on every position class,
including singleton cut points and all unbounded gaps. -/
theorem same_position_signs (qs : List ℝ[X]) {x y : ℝ}
    (h : Position (OrderIso.refl (rootCuts qs)) x y) :
    ∀ P ∈ qs, SameSign (P.eval x) (P.eval y) := by
  classical
  by_cases hx : x ∈ rootCuts qs
  · have hy : y = x := h.eq_of_eq_cut ⟨x,hx⟩ rfl
    subst y
    exact fun P _ => SameSign.refl (P.eval x)
  · let lower := (rootCuts qs).filter (fun r => r < x)
    have hgap := noncut_mem_gap (rootCuts qs) x hx
    have hygap : y ∈ gap (rootCuts qs) lower := by
      constructor
      · intro r hr
        have hr' := Finset.mem_filter.mp hr
        exact (h ⟨r,hr'.1⟩).1.mp hr'.2
      · intro r hr
        have hr' := Finset.mem_sdiff.mp hr
        exact (h ⟨r,hr'.1⟩).2.mp (hgap.2 r hr)
    intro P hP
    exact gap_signs qs lower P hP hgap hygap

/-- Exact ordered sign-table equivalence. The invariant includes root order and
all point/gap signs; it is deliberately stronger than unordered realizable signs. -/
structure SignTableEquivalence (ps qs : List ℝ[X]) where
  /-- The order isomorphism matching the real root cuts of the two polynomial families. -/
  cuts : rootCuts ps ≃o rootCuts qs
  signs : ∀ x y, Position cuts x y →
    List.Forall₂ (fun P Q => SameSign (P.eval x) (Q.eval y)) ps qs

theorem rootCuts_cons (P : ℝ[X]) (ps : List ℝ[X]) :
    rootCuts (P :: ps) = P.roots.toFinset ∪ rootCuts ps := by
  classical
  simp only [rootCuts,List.toFinset_cons,Finset.biUnion_insert]

theorem roots_membership_iff_of_signs {ps qs : List ℝ[X]} {x y : ℝ}
    (hzero : List.Forall₂ (fun P Q => (P = 0 ↔ Q = 0)) ps qs)
    (hsigns : List.Forall₂ (fun P Q => SameSign (P.eval x) (Q.eval y)) ps qs) :
    x ∈ rootCuts ps ↔ y ∈ rootCuts qs := by
  induction hzero with
  | nil => simp [rootCuts]
  | @cons P Q ps qs hzero htail ih =>
    cases hsigns with
    | cons hhead hrest =>
      simp only [rootCuts_cons,Finset.mem_union,Multiset.mem_toFinset,
        Polynomial.mem_roots',Polynomial.IsRoot]
      exact or_congr (and_congr (not_congr hzero) hhead.1) (ih hrest)

theorem forall₂_signs_trans {ps qs : List ℝ[X]} {x y z : ℝ}
    (hsigns : List.Forall₂ (fun P Q => SameSign (P.eval x) (Q.eval y)) ps qs)
    (hsame : ∀ Q ∈ qs, SameSign (Q.eval y) (Q.eval z)) :
    List.Forall₂ (fun P Q => SameSign (P.eval x) (Q.eval z)) ps qs := by
  induction hsigns with
  | nil => exact List.Forall₂.nil
  | @cons P Q ps qs hhead htail ih =>
    exact List.Forall₂.cons (hhead.trans (hsame Q (by simp)))
      (ih (fun R hR => hsame R (List.mem_cons_of_mem _ hR)))

/-- Auxiliary derivative/remainder roots may be removed after refinement.
This proves the important pruning step: the result again uses *exactly* the
original family's roots, so future recursive boundary arguments stay justified. -/
def pruneSignTable (ps qs : List ℝ[X]) (C D : Finset ℝ) (e : C ≃o D)
    (hC : rootCuts ps ⊆ C) (hD : rootCuts qs ⊆ D)
    (hzero : List.Forall₂ (fun P Q => (P = 0 ↔ Q = 0)) ps qs)
    (hsigns : ∀ x y, Position e x y →
      List.Forall₂ (fun P Q => SameSign (P.eval x) (Q.eval y)) ps qs) :
    SignTableEquivalence ps qs := by
  have hmem : ∀ c : C, ((c : ℝ) ∈ rootCuts ps ↔ (e c : ℝ) ∈ rootCuts qs) := by
    intro c
    exact roots_membership_iff_of_signs hzero (hsigns c (e c) (Position.point e c))
  let e' := restrictOrderIso e hC hD hmem
  refine ⟨e',?_⟩
  intro x y hxy
  obtain ⟨z,hxz⟩ := exists_position e x
  have hxz' : Position e' x z := hxz.restrict hC hD hmem
  have hzy : Position (OrderIso.refl (rootCuts qs)) z y := by
    intro d
    have hz := hxz' (e'.symm d)
    have hy := hxy (e'.symm d)
    change ((d : ℝ) < z ↔ (d : ℝ) < y) ∧ (z < (d : ℝ) ↔ y < (d : ℝ))
    constructor
    · simpa only [e'.apply_symm_apply] using hz.1.symm.trans hy.1
    · simpa only [e'.apply_symm_apply] using hz.2.symm.trans hy.2
  exact forall₂_signs_trans (hsigns x z hxz) (same_position_signs qs hzy)

/-- Distinct roots of the new polynomial are separated by actual derivative
roots (Rolle). Thus adding its roots contributes at most one point per old gap. -/
theorem polynomial_roots_separated (C : Finset ℝ) (P : ℝ[X])
    (hderiv : P.derivative ≠ 0)
    (hcuts : ∀ c ∈ P.derivative.roots.toFinset, c ∈ C) :
    SeparatedBy C (C ∪ P.roots.toFinset) := by
  intro x hx y hy hxy
  rcases Finset.mem_union.mp hx with hx | hx
  · exact ⟨x,hx,le_rfl,hxy.le⟩
  · rcases Finset.mem_union.mp hy with hy | hy
    · exact ⟨y,hy,hxy.le,le_rfl⟩
    · have hPx : P.eval x = 0 := (Polynomial.mem_roots'.mp (Multiset.mem_toFinset.mp hx)).2
      have hPy : P.eval y = 0 := (Polynomial.mem_roots'.mp (Multiset.mem_toFinset.mp hy)).2
      obtain ⟨c,hc,hderivc⟩ :=
        exists_deriv_eq_zero hxy P.continuous.continuousOn (hPx.trans hPy.symm)
      have hcroot : c ∈ P.derivative.roots.toFinset := by
        apply Multiset.mem_toFinset.mpr
        apply (Polynomial.mem_roots hderiv).mpr
        simpa only [Polynomial.deriv,Polynomial.IsRoot] using hderivc
      exact ⟨c,hcuts c hcroot,hc.1.le,hc.2.le⟩

end LinearStochastic.RealQECutTransport

end

end

end Papers.arxiv_2610_14975

namespace Papers.arxiv_2610_14975

section

noncomputable section

namespace LinearStochastic.RealQEProjection

open Polynomial RealQEPseudoDivision

variable {R : Type*} [CommRing R]

/-- A real-sign-preserving remainder selected from the proved pseudo-division construction. -/
def remainder (P Q : R[X]) : R[X] := by
  classical
  exact if hQ : Q = 0 then 0 else Classical.choose (exists_sign_preserving_remainder P Q hQ)

theorem remainder_degree_lt (P Q : R[X]) (hQ : Q ≠ 0) :
    (remainder P Q).degree < Q.degree := by
  simpa only [remainder, dite_eq_right hQ] using
    (Classical.choose_spec (exists_sign_preserving_remainder P Q hQ)).1

theorem remainder_signs (P Q : R[X]) (hQ : Q ≠ 0) (f : R →+* ℝ) (x : ℝ)
    (hroot : Q.eval₂ f x = 0) (hlead : f Q.leadingCoeff ≠ 0) :
    (P.eval₂ f x = 0 ↔ (remainder P Q).eval₂ f x = 0) ∧
      (0 < P.eval₂ f x ↔ 0 < (remainder P Q).eval₂ f x) := by
  simpa only [remainder, dite_eq_right hQ] using
    (Classical.choose_spec (exists_sign_preserving_remainder P Q hQ)).2 f x hroot hlead

theorem remainder_natDegree_lt (P Q : R[X]) (hq : Q.natDegree ≠ 0) :
    (remainder P Q).natDegree < Q.natDegree := by
  have hQ : Q ≠ 0 := by intro h; simp [h] at hq
  by_cases hR : remainder P Q = 0
  · simpa [hR] using Nat.pos_of_ne_zero hq
  · exact natDegree_lt_natDegree hR (remainder_degree_lt P Q hQ)

theorem eraseLead_natDegree_lt (Q : R[X]) (hq : Q.natDegree ≠ 0) :
    Q.eraseLead.natDegree < Q.natDegree := by
  have hQ : Q ≠ 0 := by intro h; simp [h] at hq
  by_cases hR : Q.eraseLead = 0
  · simpa [hR] using Nat.pos_of_ne_zero hq
  · exact natDegree_lt_natDegree hR (degree_eraseLead_lt hQ)

/-- A finite closure containing both nonzero-leading-coefficient remainder branches
and zero-leading-coefficient erasure branches. -/
def branchClosure (P Q : R[X]) : List R[X] :=
  if _hq : Q.natDegree = 0 then [Q]
  else Q :: (branchClosure P (remainder P Q) ++ branchClosure P Q.eraseLead)
termination_by Q.natDegree
decreasing_by
  · exact remainder_natDegree_lt P Q _hq
  · exact eraseLead_natDegree_lt Q _hq

theorem mem_branchClosure_self (P Q : R[X]) : Q ∈ branchClosure P Q := by
  rw [branchClosure]
  split <;> simp

/-- Every branch stays below the initial divisor degree. -/
theorem branchClosure_degree_le (P Q S : R[X]) (hS : S ∈ branchClosure P Q) :
    S.degree ≤ Q.degree := by
  fun_induction branchClosure P Q with
  | case1 Q hq =>
    simp only [List.mem_singleton] at hS
    exact le_of_eq (congrArg Polynomial.degree hS)
  | case2 Q hq ihr ihe =>
    have hQ : Q ≠ 0 := by intro h; simp [h] at hq
    rcases List.mem_cons.mp hS with h | h
    · exact le_of_eq (congrArg Polynomial.degree h)
    · rcases List.mem_append.mp h with h | h
      · exact (ihr h).trans (remainder_degree_lt P Q hQ).le
      · exact (ihe h).trans (degree_eraseLead_lt hQ).le

/-- This is the degree
invariant needed by a later maximum-degree sign-table recursion. -/
theorem branchClosure_tail_degree_lt (P Q S : R[X])
    (hS : S ∈ (branchClosure P Q).tail) : S.degree < Q.degree := by
  rw [branchClosure] at hS
  split at hS
  · simp at hS
  · rename_i hq
    have hQ : Q ≠ 0 := by intro h; simp [h] at hq
    simp only [List.tail_cons, List.mem_append] at hS
    rcases hS with h | h
    · exact (branchClosure_degree_le P (remainder P Q) S h).trans_lt (remainder_degree_lt P Q hQ)
    · exact (branchClosure_degree_le P Q.eraseLead S h).trans_lt (degree_eraseLead_lt hQ)

/-- The closure includes the true polynomial required in either leading-coefficient branch. -/
theorem branchClosure_closed (P Q S : R[X]) (hS : S ∈ branchClosure P Q)
    (hs : S.natDegree ≠ 0) :
    remainder P S ∈ branchClosure P Q ∧ S.eraseLead ∈ branchClosure P Q := by
  fun_induction branchClosure P Q with
  | case1 Q hq =>
    simp only [List.mem_singleton] at hS
    subst S
    exact False.elim (hs hq)
  | case2 Q hq ihr ihe =>
    rcases List.mem_cons.mp hS with h | h
    · subst S
      exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (mem_branchClosure_self P
          (remainder P Q))),
        List.mem_cons_of_mem _ (List.mem_append_right _ (mem_branchClosure_self P Q.eraseLead))⟩
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨hr,he⟩ := ihr h
        exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ hr),
          List.mem_cons_of_mem _ (List.mem_append_left _ he)⟩
      · obtain ⟨hr,he⟩ := ihe h
        exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ hr),
          List.mem_cons_of_mem _ (List.mem_append_right _ he)⟩

/-- The zero-leading branch preserves the complete specialized polynomial, not only
its value at a particular proposed root. -/
theorem map_eraseLead_of_leading_zero (Q : R[X]) (f : R →+* ℝ)
    (hl : f Q.leadingCoeff = 0) : Q.eraseLead.map f = Q.map f := by
  have h := congrArg (Polynomial.map f) Q.eraseLead_add_C_mul_X_pow
  simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, hl, Polynomial.C_0, zero_mul, add_zero] using h

/-- Every nonzero real specialization has a member of the finite symbolic closure
with exactly the same specialized polynomial and a nonvanishing symbolic leading coefficient. -/
theorem branchClosure_specialization (P Q : R[X]) (f : R →+* ℝ) (hQ : Q.map f ≠ 0) :
    ∃ S ∈ branchClosure P Q, S.map f = Q.map f ∧ f S.leadingCoeff ≠ 0 := by
  fun_induction branchClosure P Q with
  | case1 Q hq =>
    refine ⟨Q,by simp,rfl,?_⟩
    intro hl
    have he : Q = C Q.leadingCoeff := by
      simpa only [leadingCoeff,hq] using eq_C_of_natDegree_eq_zero hq
    apply hQ
    rw [he]
    simp only [Polynomial.map_C,hl,Polynomial.C_0]
  | case2 Q hq ihr ihe =>
    by_cases hl : f Q.leadingCoeff = 0
    · have he := map_eraseLead_of_leading_zero Q f hl
      obtain ⟨S,hS,hmap,hlS⟩ := ihe (he ▸ hQ)
      exact ⟨S,List.mem_cons_of_mem _ (List.mem_append_right _ hS),hmap.trans he,hlS⟩
    · exact ⟨Q,by simp,rfl,hl⟩

end LinearStochastic.RealQEProjection

end

end

end Papers.arxiv_2610_14975

namespace Papers.arxiv_2610_14975

section

noncomputable section

namespace LinearStochastic.RealQERecursiveProjection

open Polynomial RealQEProjection

variable {R : Type*} [CommRing R]

/-- Additional polynomials after removing the chosen maximal-degree dividend.
The other original polynomials are retained separately, without duplication. -/
def additions (P : R[X]) (qs : List R[X]) : List R[X] :=
  branchClosure P P.derivative ++ branchClosure P P.eraseLead ++
    qs.flatMap (fun Q => (branchClosure P Q).tail)

/-- The list of remaining polynomials together with the auxiliary projection branches generated
by the chosen polynomial `P`. -/
def lowerFamily (P : R[X]) (qs : List R[X]) : List R[X] := qs ++ additions P qs

theorem additions_natDegree_lt (P : R[X]) (qs : List R[X])
    (hp : P.natDegree ≠ 0) (hmax : ∀ Q ∈ qs, Q.natDegree ≤ P.natDegree)
    (S : R[X]) (hs : S ∈ additions P qs) : S.natDegree < P.natDegree := by
  have hP : P ≠ 0 := by intro h; simp [h] at hp
  have degree_to_nat {U V : R[X]} (hd : U.degree ≤ V.degree) : U.natDegree ≤ V.natDegree :=
    Polynomial.natDegree_le_natDegree hd
  rcases List.mem_append.mp hs with hs | hs
  · rcases List.mem_append.mp hs with hs | hs
    · exact (degree_to_nat (branchClosure_degree_le P P.derivative S hs)).trans_lt
        (Polynomial.natDegree_derivative_lt hp)
    · exact (degree_to_nat (branchClosure_degree_le P P.eraseLead S hs)).trans_lt
        (eraseLead_natDegree_lt P hp)
  · obtain ⟨Q,hQ,hs⟩ := List.mem_flatMap.mp hs
    have hd := branchClosure_tail_degree_lt P Q S hs
    by_cases hS : S = 0
    · simpa [hS] using Nat.pos_of_ne_zero hp
    · exact (Polynomial.natDegree_lt_natDegree hS hd).trans_le (hmax Q hQ)

/-- The actual multiset measure, counting repeated polynomial occurrences. -/
def degreeMeasure (qs : List R[X]) : Multiset ℕ := (qs.map Polynomial.natDegree : List ℕ)

theorem lowerFamily_degree_descent (P : R[X]) (qs : List R[X])
    (hp : P.natDegree ≠ 0) (hmax : ∀ Q ∈ qs, Q.natDegree ≤ P.natDegree) :
    Multiset.IsDershowitzMannaLT (degreeMeasure (lowerFamily P qs))
      (degreeMeasure (P :: qs)) := by
  refine ⟨degreeMeasure qs, degreeMeasure (additions P qs), {P.natDegree}, ?_, ?_, ?_, ?_⟩
  · simp
  · simp [degreeMeasure, lowerFamily]
  · change P.natDegree ::ₘ degreeMeasure qs = degreeMeasure qs + {P.natDegree}
    simp [Multiset.add_comm]
  · intro d hd
    obtain ⟨S,hS,rfl⟩ :=
      List.mem_map.mp (show d ∈ (additions P qs).map Polynomial.natDegree from hd)
    exact ⟨P.natDegree,by simp,additions_natDegree_lt P qs hp hmax S hS⟩

/-- Every removed polynomial has its original derivative in the recursive input. -/
theorem derivative_mem_lowerFamily (P : R[X]) (qs : List R[X]) :
    P.derivative ∈ lowerFamily P qs := by
  exact List.mem_append_right _ (List.mem_append_left _
    (List.mem_append_left _ (mem_branchClosure_self P P.derivative)))

theorem eraseLead_mem_lowerFamily (P : R[X]) (qs : List R[X]) :
    P.eraseLead ∈ lowerFamily P qs := by
  exact List.mem_append_right _ (List.mem_append_left _
    (List.mem_append_right _ (mem_branchClosure_self P P.eraseLead)))

theorem branchClosure_mem_lowerFamily (P : R[X]) (qs : List R[X])
    (Q : R[X]) (hQ : Q ∈ qs) (S : R[X]) (hS : S ∈ branchClosure P Q) :
    S ∈ lowerFamily P qs := by
  by_cases hSQ : S = Q
  · subst S
    exact List.mem_append_left _ hQ
  · have ht : S ∈ (branchClosure P Q).tail := by
      rw [branchClosure] at hS ⊢
      by_cases hq : Q.natDegree = 0
      · simp only [hq, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hS
        exact False.elim (hSQ hS)
      · simpa [hq, hSQ] using hS
    exact List.mem_append_right _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨Q,hQ,ht⟩))

/-- The recursive input is closed under the two operations needed at every
nonconstant boundary polynomial, including boundaries added by the recursion. -/
theorem lowerFamily_closed (P : R[X]) (qs : List R[X]) (S : R[X])
    (hs : S ∈ lowerFamily P qs) (hd : S.natDegree ≠ 0) :
    remainder P S ∈ lowerFamily P qs ∧ S.eraseLead ∈ lowerFamily P qs := by
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨hr,he⟩ := branchClosure_closed P S S (mem_branchClosure_self P S) hd
    exact ⟨branchClosure_mem_lowerFamily P qs S hs _ hr,
      branchClosure_mem_lowerFamily P qs S hs _ he⟩
  · rcases List.mem_append.mp hs with hs | hs
    · rcases List.mem_append.mp hs with hs | hs
      · obtain ⟨hr,he⟩ := branchClosure_closed P P.derivative S hs hd
        exact ⟨List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hr)),
          List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ he))⟩
      · obtain ⟨hr,he⟩ := branchClosure_closed P P.eraseLead S hs hd
        exact ⟨List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hr)),
          List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ he))⟩
    · obtain ⟨Q,hQ,hs⟩ := List.mem_flatMap.mp hs
      obtain ⟨hr,he⟩ := branchClosure_closed P Q S (List.mem_of_mem_tail hs) hd
      exact ⟨branchClosure_mem_lowerFamily P qs Q hQ _ hr,
        branchClosure_mem_lowerFamily P qs Q hQ _ he⟩

/-- Closure is transitive: all descendants of an already retained boundary
remain in the same recursive family. -/
theorem branchClosure_contained (P Q : R[X]) (T : R[X] → Prop)
    (hclosed : ∀ S, T S → S.natDegree ≠ 0 → T (remainder P S) ∧ T S.eraseLead) :
    T Q → ∀ S ∈ branchClosure P Q, T S := by
  fun_induction branchClosure P Q with
  | case1 Q hq =>
    intro hQ S hS
    have he : S = Q := List.mem_singleton.mp hS
    exact he ▸ hQ
  | case2 Q hq ihr ihe =>
    intro hQ S hS
    rcases List.mem_cons.mp hS with h | h
    · exact h ▸ hQ
    · obtain ⟨hr,he⟩ := hclosed Q hQ hq
      rcases List.mem_append.mp h with h | h
      · exact ihr hr S h
      · exact ihe he S h

theorem lowerFamily_branchClosure (P Q : R[X]) (qs : List R[X])
    (hQ : Q ∈ lowerFamily P qs) :
    ∀ S ∈ branchClosure P Q, S ∈ lowerFamily P qs :=
  branchClosure_contained P Q (fun S => S ∈ lowerFamily P qs)
    (fun S hs hd => lowerFamily_closed P qs S hs hd) hQ

/-- Select a maximal-degree polynomial only when a positive-degree one exists. -/
def HasPositiveDegree (qs : List R[X]) : Prop := ∃ P ∈ qs, P.natDegree ≠ 0

theorem exists_max_polynomial (qs : List R[X]) (hq : HasPositiveDegree qs) :
    ∃ P ∈ qs, P.natDegree ≠ 0 ∧ ∀ Q ∈ qs, Q.natDegree ≤ P.natDegree := by
  classical
  obtain ⟨Q,hQ,hd⟩ := hq
  obtain ⟨P,hP,hmax⟩ := Finset.exists_max_image qs.toFinset Polynomial.natDegree
    ⟨Q,List.mem_toFinset.mpr hQ⟩
  refine ⟨P,List.mem_toFinset.mp hP,?_,fun S hS => hmax S (List.mem_toFinset.mpr hS)⟩
  have hm := hmax Q (List.mem_toFinset.mpr hQ)
  omega

/-- A polynomial of maximal natural degree selected from a finite list containing a polynomial
of positive degree. -/
def maxPolynomial (qs : List R[X]) (hq : HasPositiveDegree qs) : R[X] :=
  Classical.choose (exists_max_polynomial qs hq)

theorem maxPolynomial_spec (qs : List R[X]) (hq : HasPositiveDegree qs) :
    maxPolynomial qs hq ∈ qs ∧ (maxPolynomial qs hq).natDegree ≠ 0 ∧
      ∀ Q ∈ qs, Q.natDegree ≤ (maxPolynomial qs hq).natDegree :=
  Classical.choose_spec (exists_max_polynomial qs hq)

def reducedFamily (qs : List R[X]) (hq : HasPositiveDegree qs) : List R[X] := by
  classical
  exact lowerFamily (maxPolynomial qs hq) (qs.erase (maxPolynomial qs hq))

theorem degreeMeasure_perm {qs rs : List R[X]} (h : qs.Perm rs) :
    degreeMeasure qs = degreeMeasure rs :=
  Multiset.coe_eq_coe.mpr (h.map Polynomial.natDegree)

theorem reducedFamily_descent (qs : List R[X]) (hq : HasPositiveDegree qs) :
    Multiset.IsDershowitzMannaLT (degreeMeasure (reducedFamily qs hq)) (degreeMeasure qs) := by
  classical
  obtain ⟨hm,hp,hmax⟩ := maxPolynomial_spec qs hq
  have he := degreeMeasure_perm (List.perm_cons_erase hm)
  rw [he]
  exact lowerFamily_degree_descent _ _ hp (fun Q hQ => hmax Q (List.mem_of_mem_erase hQ))

/-- A concrete finite coefficient family. Termination uses the well-founded
multiset order; one removed degree may be replaced by any finite number of smaller ones. -/
def projectionCoefficients (qs : List R[X]) : List R := by
  classical
  exact if hq : HasPositiveDegree qs then
    (maxPolynomial qs hq).leadingCoeff :: projectionCoefficients (reducedFamily qs hq)
  else qs.map (fun P => P.coeff 0)
termination_by degreeMeasure qs
decreasing_by exact reducedFamily_descent qs hq

/-- Exact induction rule for proving a semantic invariant of the concrete
coefficient recursion. The high-degree semantic step must still be proved by its caller. -/
theorem projectionCoefficients_induction
    (T : List R[X] → List R → Prop)
    (hconstant : ∀ qs, (∀ P ∈ qs, P.natDegree = 0) → T qs (qs.map (fun P => P.coeff 0)))
    (hstep : ∀ qs (hq : HasPositiveDegree qs),
      T (reducedFamily qs hq) (projectionCoefficients (reducedFamily qs hq)) →
      T qs ((maxPolynomial qs hq).leadingCoeff :: projectionCoefficients (reducedFamily qs hq))) :
    ∀ qs, T qs (projectionCoefficients qs) := by
  intro qs
  fun_induction projectionCoefficients qs with
  | case1 qs hq ih => exact hstep qs hq ih
  | case2 qs hq =>
    apply hconstant qs
    intro P hP
    by_contra hp
    exact hq ⟨P,hP,hp⟩

/-- Every input leading coefficient is explicitly tested by the finite recursion. -/
theorem leadingCoeff_mem_projectionCoefficients (qs : List R[X]) :
    ∀ P ∈ qs, P.leadingCoeff ∈ projectionCoefficients qs := by
  classical
  apply projectionCoefficients_induction (fun qs cs => ∀ P ∈ qs, P.leadingCoeff ∈ cs)
  · intro rs hrs P hP
    apply List.mem_map.mpr
    exact ⟨P,hP,by simp only [Polynomial.leadingCoeff,hrs P hP]⟩
  · intro rs hr ih P hP
    by_cases he : P = maxPolynomial rs hr
    · subst P
      exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      apply ih P
      exact List.mem_append_left _ ((List.mem_erase_of_ne he).mpr hP)

/-- In fact every nonzero symbolic coefficient is tested: erasing a vanished
leading term cannot lose any later degree or sign branch. -/
theorem coeff_mem_projectionCoefficients (qs : List R[X]) :
    ∀ P ∈ qs, ∀ k, P.coeff k ≠ 0 → P.coeff k ∈ projectionCoefficients qs := by
  classical
  apply projectionCoefficients_induction
    (fun qs cs => ∀ P ∈ qs, ∀ k, P.coeff k ≠ 0 → P.coeff k ∈ cs)
  · intro rs hrs P hP k hk
    have hkzero : k = 0 := by
      have hle := Polynomial.le_natDegree_of_ne_zero hk
      have hd := hrs P hP
      omega
    subst k
    exact List.mem_map.mpr ⟨P,hP,rfl⟩
  · intro rs hr ih P hP k hk
    by_cases he : P = maxPolynomial rs hr
    · subst P
      by_cases hd : k = (maxPolynomial rs hr).natDegree
      · subst k
        exact List.mem_cons_self
      · have hc := Polynomial.eraseLead_coeff_of_ne (f := maxPolynomial rs hr) k hd
        apply List.mem_cons_of_mem
        rw [← hc]
        exact ih _ (eraseLead_mem_lowerFamily _ _) k (hc ▸ hk)
    · apply List.mem_cons_of_mem
      exact ih P (List.mem_append_left _ ((List.mem_erase_of_ne he).mpr hP)) k hk

end LinearStochastic.RealQERecursiveProjection

end

end

end Papers.arxiv_2610_14975
