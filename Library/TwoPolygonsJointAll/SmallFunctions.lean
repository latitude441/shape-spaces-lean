/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.Defs
public import Library.SemialgProj.Main
public import Library.TwoPolygonsJointAll.Words

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
R7 (Lemma 6), SMALL FUNCTIONS.
Call (r, w) bad if there are y in S with |y|^2 <= r and 0 < e <= w with (y, e) not in G. For each r there is w > 0 such that (r, w) is not bad, because {y in S : |y|^2 <= r} is compact. The set of the bad pairs is a projection of a set over Q, with the real algebraic coefficients as further coordinates (`lift_sa`, `wset_iff`); by the projection theorem finitely many polynomials in r, w decide it by their signs. For a polynomial g(r, w) = w^a (q(r) + w h(r, w)), q /= 0, the sign does not depend on w for r >= R and w (C (1 + r)^N) <= 1 (`stb`). So for r >= R a bad pair in this region makes all pairs (r, w'), w' small, bad, which is false. For r < R one w serves.

Notes on the statements. |y|^2 is the sum of the squares of the coordinates. The projection theorem is used as a proved unit and not as a citation. No cited theorem.

=== STATEMENTS
* smallFun : S closed and semialgebraic over the real algebraic numbers, G semialgebraic, each point of S has a neighbourhood and an e* > 0 with (y, e) in G for 0 < e < e*: then there are positive integers C, N with (y, e) in G for all y in S and 0 < e <= 1/(C (1 + |y|^2)^N).
* lift_sa : a set over the real algebraic numbers is a section of a set over the rational numbers
* two_var : a polynomial over ℚ in r, w and the coefficients is a polynomial in r and w
-/

/-! # Two polygons joint all: small functions

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Filter Topology

set_option linter.unusedSectionVars false

namespace PT4.Jl

open PT4.Jc PT4.Sa

section mv

open MvPolynomial

/-- the coefficients of p as coordinates -/
noncomputable def lif {k : Type} (p : MvPolynomial k Ralg) : MvPolynomial (k ⊕ Ralg) ℚ := ∑ d ∈ p.support, X (.inr (p.coeff d)) * ∏ i ∈ d.support, X (.inl i) ^ d i

/-- the values of the coefficient coordinates -/
def cf : Ralg → ℝ := fun a => (a : ℝ)

theorem lif_val {k : Type} (p : MvPolynomial k Ralg) (y : k → ℝ) : aeval (Sum.elim y cf) (lif p) = aeval y p := by
  rw [aeval_def (y) p, eval₂_eq]
  unfold lif
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, map_prod, aeval_X]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, aeval_X]; rfl

/-- a set over the real algebraic numbers is a section of a set over the rational numbers -/
theorem lift_sa {k : Type} {G : Set (k → ℝ)} (h : SAlg G) : ∃ T : Set (k ⊕ Ralg → ℝ), SemiAlg T ∧ ∀ y, y ∈ G ↔ Sum.elim y cf ∈ T := by
  classical
  obtain ⟨m, P, Q, rfl⟩ := h
  refine ⟨(⋂ i : Fin m, ({x : k ⊕ Ralg → ℝ | (∀ p ∈ P i, aeval x (lif p) = 0) ∧ ∀ p ∈ Q i, 0 < aeval x (lif p)})ᶜ)ᶜ, ?_, fun y => ?_⟩
  · refine (SemiAlg.iInter fun i => (Basic.sa ⟨(P i).image lif, (Q i).image lif, ?_⟩).compl).compl
    ext x; simp
  · simp only [Set.mem_compl_iff, Set.mem_iInter, not_forall, not_not, Set.mem_ofPred_eq, lif_val]

end mv

/-! ## 2. Signs of a polynomial in r and w for large r and small w -/
open Polynomial in
theorem bd1 (q : ℝ[X]) : ∃ C N : ℕ, ∀ r : ℝ, 0 ≤ r → |q.eval r| ≤ C * (1 + r) ^ N := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C, N, h⟩ := hp
    obtain ⟨C', N', h'⟩ := hq
    refine ⟨C + C', N + N', fun r hr => ?_⟩
    rw [eval_add]
    have a : (1 : ℝ) ≤ (1 + r) ^ N := one_le_pow₀ (by linarith)
    have b : (1 : ℝ) ≤ (1 + r) ^ N' := one_le_pow₀ (by linarith)
    have c : (C : ℝ) * (1 + r) ^ N ≤ C * ((1 + r) ^ N * (1 + r) ^ N') := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) b) (Nat.cast_nonneg _)
    have d : (C' : ℝ) * (1 + r) ^ N' ≤ C' * ((1 + r) ^ N * (1 + r) ^ N') := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) a) (Nat.cast_nonneg _)
    calc _ ≤ |p.eval r| + |q.eval r| := abs_add_le _ _
      _ ≤ _ := add_le_add ((h r hr).trans c) ((h' r hr).trans d)
      _ = _ := by push_cast; rw [pow_add]; ring
  | monomial n a =>
    obtain ⟨C, hC⟩ := exists_nat_ge |a|
    refine ⟨C, n, fun r hr => ?_⟩
    rw [eval_monomial, abs_mul, abs_of_nonneg (pow_nonneg hr n)]
    exact mul_le_mul hC (pow_le_pow_left₀ hr (by linarith) n) (pow_nonneg hr n) (Nat.cast_nonneg _)

open Polynomial in
theorem bd2 (g : ℝ[X][X]) : ∃ C N : ℕ, ∀ r w : ℝ, 0 ≤ r → 0 ≤ w → w ≤ 1 → |g.evalEval r w| ≤ C * (1 + r) ^ N := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C, N, h⟩ := hp
    obtain ⟨C', N', h'⟩ := hq
    refine ⟨C + C', N + N', fun r w hr h0 h1 => ?_⟩
    rw [evalEval_add]
    have a : (1 : ℝ) ≤ (1 + r) ^ N := one_le_pow₀ (by linarith)
    have b : (1 : ℝ) ≤ (1 + r) ^ N' := one_le_pow₀ (by linarith)
    have c : (C : ℝ) * (1 + r) ^ N ≤ C * ((1 + r) ^ N * (1 + r) ^ N') := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) b) (Nat.cast_nonneg _)
    have d : (C' : ℝ) * (1 + r) ^ N' ≤ C' * ((1 + r) ^ N * (1 + r) ^ N') := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) a) (Nat.cast_nonneg _)
    calc _ ≤ |p.evalEval r w| + |q.evalEval r w| := abs_add_le _ _
      _ ≤ _ := add_le_add ((h r w hr h0 h1).trans c) ((h' r w hr h0 h1).trans d)
      _ = _ := by push_cast; rw [pow_add]; ring
  | monomial n a =>
    obtain ⟨C, N, h⟩ := bd1 a
    refine ⟨C, N, fun r w hr h0 h1 => ?_⟩
    have e : (Polynomial.monomial n a).evalEval r w = a.eval r * w ^ n := by
      unfold evalEval; rw [eval_monomial, eval_mul, eval_pow, eval_C]
    rw [e, abs_mul, abs_of_nonneg (pow_nonneg h0 n)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h0 h1)).trans (h r hr)

/-- the sign of g(r, w) does not depend on w for r ≥ R and 0 < w ≤ 1/(C (1 + r)^N) -/
def Stb (f : ℝ → ℝ → ℝ) (R C N : ℕ) : Prop := ∀ r w w' : ℝ, R ≤ r → 0 < w → 0 < w' → w * (C * (1 + r) ^ N) ≤ 1 → w' * (C * (1 + r) ^ N) ≤ 1 → Same (f r w) (f r w')

theorem Stb.mono {f : ℝ → ℝ → ℝ} {R C N R' C' N' : ℕ} (h : Stb f R C N) (h1 : R ≤ R') (h2 : C ≤ C') (h3 : N ≤ N') : Stb f R' C' N' := by
  intro r w w' a b c d e
  have r0 : (0 : ℝ) ≤ r := (Nat.cast_nonneg R').trans a
  have k : (C : ℝ) * (1 + r) ^ N ≤ C' * (1 + r) ^ N' := mul_le_mul (by exact_mod_cast h2) (pow_le_pow_right₀ (by linarith) h3) (by positivity) (Nat.cast_nonneg _)
  exact h r w w' ((by exact_mod_cast h1 : (R : ℝ) ≤ R').trans a) b c ((mul_le_mul_of_nonneg_left k b.le).trans d) ((mul_le_mul_of_nonneg_left k c.le).trans e)

theorem same_refl (a : ℝ) : Same a a := ⟨Iff.rfl, Iff.rfl⟩

theorem same_of {a b : ℝ} (h : 0 < a ∧ 0 < b ∨ a < 0 ∧ b < 0) : Same a b := by
  unfold Same
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · constructor <;> constructor <;> intro q <;> first | assumption | linarith
  · constructor <;> constructor <;> intro q <;> first | assumption | linarith

open Polynomial in
theorem stb (g : ℝ[X][X]) : ∃ R C N : ℕ, Stb (fun r w => g.evalEval r w) R C N := by
  by_cases hg : g = 0
  · exact ⟨0, 0, 0, fun r w w' _ _ _ _ _ => by simp only [hg, evalEval_zero]; exact same_refl 0⟩
  obtain ⟨h, e, hh⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd g hg 0
  set a := rootMultiplicity 0 g
  rw [C_0, sub_zero] at e hh
  have q0 : h.coeff 0 ≠ 0 := fun q => hh (X_dvd_iff.2 q)
  set q := h.coeff 0
  obtain ⟨R, c, c0, hR⟩ : ∃ (R : ℕ) (c : ℝ), 0 < c ∧ ∀ r : ℝ, R ≤ r → c ≤ |q.eval r| := by
    by_cases dq : 0 < q.degree
    · have := (Polynomial.abs_tendsto_atTop q dq).eventually_ge_atTop 1
      obtain ⟨R, hR⟩ := eventually_atTop.1 this
      obtain ⟨R', hR'⟩ := exists_nat_ge R
      exact ⟨R', 1, one_pos, fun r hr => hR r (hR'.trans hr)⟩
    · have := eq_C_of_degree_le_zero (not_lt.1 dq)
      refine ⟨0, |q.coeff 0|, abs_pos.2 fun z => q0 (by rw [this, z, C_0]), fun r _ => ?_⟩
      rw [this]; simp
  obtain ⟨C1, N, hb⟩ := bd2 h.divX
  obtain ⟨C2, hC2⟩ := exists_nat_gt (C1 / c)
  have val : ∀ r w, g.evalEval r w = w ^ a * (q.eval r + w * h.divX.evalEval r w) := fun r w => by
    have e2 : h = h.divX * X + Polynomial.C q := (divX_mul_X_add h).symm
    conv_lhs => rw [e, e2]
    simp only [evalEval, eval_mul, eval_pow, eval_X, eval_add, eval_C]
    ring
  -- the sign is that of q(r)
  have key : ∀ r w : ℝ, R ≤ r → 0 < w → w * (((C2 + 1 : ℕ) : ℝ) * (1 + r) ^ N) ≤ 1 → 0 < q.eval r ∧ 0 < g.evalEval r w ∨ q.eval r < 0 ∧ g.evalEval r w < 0 := by
    intro r w hr h0 h1
    have r0 : (0 : ℝ) ≤ r := (Nat.cast_nonneg R).trans hr
    have p1 : (1 : ℝ) ≤ (1 + r) ^ N := one_le_pow₀ (by linarith)
    have w1 : w ≤ 1 := by
      push_cast at h1
      have : 1 ≤ ((C2 : ℝ) + 1) * (1 + r) ^ N := by nlinarith [(Nat.cast_nonneg C2 : (0 : ℝ) ≤ C2)]
      nlinarith
    have b1 := hb r w r0 h0.le w1
    have b2 : |w * h.divX.evalEval r w| < c := by
      rw [abs_mul, abs_of_pos h0]
      rw [div_lt_iff₀ c0] at hC2
      push_cast at h1
      have p0 : 0 < (1 + r) ^ N := by linarith
      have : w * ((C1 : ℝ) * (1 + r) ^ N) < c := by
        have h3 : w * (1 + r) ^ N * C1 < w * (1 + r) ^ N * ((C2 + 1) * c) := mul_lt_mul_of_pos_left (by nlinarith) (mul_pos h0 p0)
        nlinarith
      exact (mul_le_mul_of_nonneg_left b1 h0.le).trans_lt this
    have b3 := hR r hr
    rw [abs_lt] at b2
    have pw : 0 < w ^ a := pow_pos h0 a
    rw [val]
    rcases le_abs.1 b3 with b3 | b3
    · exact .inl ⟨by linarith, mul_pos pw (by linarith)⟩
    · exact .inr ⟨by linarith, mul_neg_of_pos_of_neg pw (by linarith)⟩
  refine ⟨R, C2 + 1, N, fun r w w' hr h0 h0' h1 h1' => ?_⟩
  have a1 := key r w hr h0 h1
  have a2 := key r w' hr h0' h1'
  apply same_of
  rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
  · exact .inl ⟨a1.2, a2.2⟩
  · linarith [a1.1, a2.1]
  · linarith [a1.1, a2.1]
  · exact .inr ⟨a1.2, a2.2⟩

/-- the point (r, w) with the coefficient coordinates -/
def pt (r w : ℝ) : Bool ⊕ Ralg → ℝ := Sum.elim (fun b => if b then w else r) cf

open Polynomial in
/-- a polynomial over ℚ in r, w and the coefficients is a polynomial in r and w -/
theorem two_var (c : MvPolynomial (Bool ⊕ Ralg) ℚ) : ∃ g : ℝ[X][X], ∀ r w, MvPolynomial.aeval (pt r w) c = g.evalEval r w := by
  let v : Bool ⊕ Ralg → ℝ[X][X] := Sum.elim (fun b => if b then Polynomial.X else Polynomial.C Polynomial.X) fun a => Polynomial.C (Polynomial.C (cf a))
  refine ⟨MvPolynomial.aeval v c, fun r w => ?_⟩
  induction c using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.algHom_C, MvPolynomial.algHom_C]
    have : algebraMap ℚ ℝ[X][X] a = Polynomial.C (Polynomial.C (algebraMap ℚ ℝ a)) := rfl
    rw [this, evalEval_C, eval_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, evalEval_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, evalEval_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    congr 1
    rcases i with b | a
    · cases b
      · show r = evalEval r w (Polynomial.C Polynomial.X); rw [evalEval_C, eval_X]
      · show w = evalEval r w Polynomial.X; unfold evalEval; rw [eval_X, eval_C]
    · show cf a = evalEval r w (Polynomial.C (Polynomial.C (cf a))); rw [evalEval_C, eval_C]

theorem stb_all (D : Finset (MvPolynomial (Bool ⊕ Ralg) ℚ)) : ∃ R C N : ℕ, ∀ c ∈ D, Stb (fun r w => MvPolynomial.aeval (pt r w) c) R C N := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨0, 0, 0, fun c hc => absurd hc (Finset.notMem_empty c)⟩
  | insert a D _ ih =>
    obtain ⟨R, C, N, h⟩ := ih
    obtain ⟨g, hg⟩ := two_var a
    obtain ⟨R', C', N', h'⟩ := stb g
    refine ⟨R + R', C + C', N + N', fun c hc => ?_⟩
    rcases Finset.mem_insert.1 hc with rfl | hc
    · have : (fun r w => MvPolynomial.aeval (pt r w) c) = fun r w => g.evalEval r w := by funext r w; exact hg r w
      rw [this]; exact h'.mono (by omega) (by omega) (by omega)
    · exact (h c hc).mono (by omega) (by omega) (by omega)

section wset

open MvPolynomial

variable {k : Type} [Fintype k]

/-- the coordinates of (r, w; coefficients) and of (y, e) -/
abbrev Co (k : Type) : Type := (Bool ⊕ Ralg) ⊕ (k ⊕ Unit)

def fS (k : Type) : k ⊕ Ralg → Co k := Sum.elim (fun j => .inr (.inl j)) fun a => .inl (.inr a)

def fG (k : Type) : (k ⊕ Unit) ⊕ Ralg → Co k := Sum.elim (fun j => .inr j) fun a => .inl (.inr a)

noncomputable def q1 (k : Type) [Fintype k] : MvPolynomial (Co k) ℚ := ∑ i : k, X (.inr (.inl i)) ^ 2 - X (.inl (.inl false))

noncomputable def q2 (k : Type) : MvPolynomial (Co k) ℚ := X (.inr (.inr ()))

noncomputable def q3 (k : Type) : MvPolynomial (Co k) ℚ := X (.inr (.inr ())) - X (.inl (.inl true))

/-- the pairs of a pair (r, w) and a point (y, e) that is bad for it -/
def Wset (TS : Set (k ⊕ Ralg → ℝ)) (TG : Set ((k ⊕ Unit) ⊕ Ralg → ℝ)) : Set (Co k → ℝ) :=
  {x | (fun i => x (fS k i)) ∈ TS} ∩ ({x | (fun i => x (fG k i)) ∈ TG}ᶜ ∩ ({x | 0 < aeval x (q1 k)}ᶜ ∩ ({x | 0 < aeval x (q2 k)} ∩ {x | 0 < aeval x (q3 k)}ᶜ)))

theorem wset_sa {TS : Set (k ⊕ Ralg → ℝ)} {TG : Set ((k ⊕ Unit) ⊕ Ralg → ℝ)} (h : SemiAlg TS) (h' : SemiAlg TG) : SemiAlg (Wset TS TG) :=
  (h.preimX (fS k)).inter ((h'.preimX (fG k)).compl.inter ((sa_pos (q1 k)).compl.inter ((sa_pos (q2 k)).inter (sa_pos (q3 k)).compl)))

theorem wset_iff (TS : Set (k ⊕ Ralg → ℝ)) (TG : Set ((k ⊕ Unit) ⊕ Ralg → ℝ)) (r w : ℝ) (z : k ⊕ Unit → ℝ) : Sum.elim (pt r w) z ∈ Wset TS TG ↔
    Sum.elim (fun i => z (.inl i)) cf ∈ TS ∧ Sum.elim z cf ∉ TG ∧ ∑ i, z (.inl i) ^ 2 ≤ r ∧ 0 < z (.inr ()) ∧ z (.inr ()) ≤ w := by
  have e1 : (fun i => (Sum.elim (pt r w) z : Co k → ℝ) (fS k i)) = Sum.elim (fun i => z (.inl i)) cf := by funext i; rcases i with i | i <;> rfl
  have e2 : (fun i => (Sum.elim (pt r w) z : Co k → ℝ) (fG k i)) = Sum.elim z cf := by funext i; rcases i with i | i <;> rfl
  have v1 : aeval (Sum.elim (pt r w) z : Co k → ℝ) (q1 k) = ∑ i, z (.inl i) ^ 2 - r := by
    unfold q1; rw [map_sub, map_sum, aeval_X]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow, aeval_X]; rfl
  have v2 : aeval (Sum.elim (pt r w) z : Co k → ℝ) (q2 k) = z (.inr ()) := by unfold q2; rw [aeval_X]; rfl
  have v3 : aeval (Sum.elim (pt r w) z : Co k → ℝ) (q3 k) = z (.inr ()) - w := by unfold q3; rw [map_sub, aeval_X, aeval_X]; rfl
  show ((fun i => (Sum.elim (pt r w) z : Co k → ℝ) (fS k i)) ∈ TS ∧ ¬ ((fun i => (Sum.elim (pt r w) z : Co k → ℝ) (fG k i)) ∈ TG) ∧ ¬ (0 < aeval (Sum.elim (pt r w) z : Co k → ℝ) (q1 k)) ∧ 0 < aeval (Sum.elim (pt r w) z : Co k → ℝ) (q2 k) ∧ ¬ (0 < aeval (Sum.elim (pt r w) z : Co k → ℝ) (q3 k))) ↔ _
  rw [e1, e2, v1, v2, v3, sub_pos, sub_pos, not_lt, not_lt]

end wset

/-- R7 (Lemma 6) -/
theorem smallFun : SmallFun := by
  classical
  intro k _ S hS sS G sG hloc
  obtain ⟨TS, tS, hTS⟩ := lift_sa sS
  obtain ⟨TG, tG, hTG⟩ := lift_sa sG
  -- the bad pairs (r, w)
  let Bad : ℝ → ℝ → Prop := fun r w => ∃ y ∈ S, ∑ i, y i ^ 2 ≤ r ∧ ∃ e : ℝ, 0 < e ∧ e ≤ w ∧ (Sum.elim y fun _ => e : k ⊕ Unit → ℝ) ∉ G
  have mono : ∀ {r r' w w'}, r ≤ r' → w ≤ w' → Bad r w → Bad r' w' := fun h h' ⟨y, a, b, e, c, d, f⟩ => ⟨y, a, b.trans h, e, c, d.trans h', f⟩
  -- compactness
  have small : ∀ r : ℝ, ∃ w : ℝ, 0 < w ∧ ¬ Bad r w := by
    intro r
    have cK : IsCompact (S ∩ {y | ∑ i, y i ^ 2 ≤ r}) := by
      refine Metric.isCompact_of_isClosed_isBounded (hS.inter (isClosed_le (by fun_prop) continuous_const)) ?_
      refine (Metric.isBounded_closedBall (x := (0 : k → ℝ)) (r := Real.sqrt r)).subset ?_
      rintro y ⟨-, hy⟩
      have hy : ∑ i, y i ^ 2 ≤ r := hy
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg r)]
      intro i
      rw [Real.norm_eq_abs]
      exact Real.abs_le_sqrt ((Finset.single_le_sum (f := fun i => y i ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hy)
    have : ∃ e0 : ℝ, 0 < e0 ∧ ∀ y ∈ S ∩ {y | ∑ i, y i ^ 2 ≤ r}, ∀ e : ℝ, 0 < e → e < e0 → (Sum.elim y fun _ => e : k ⊕ Unit → ℝ) ∈ G := by
      refine cK.induction_on (p := fun K => ∃ e0 : ℝ, 0 < e0 ∧ ∀ y ∈ K, ∀ e : ℝ, 0 < e → e < e0 → (Sum.elim y fun _ => e : k ⊕ Unit → ℝ) ∈ G) ⟨1, one_pos, fun y hy => absurd hy (Set.notMem_empty y)⟩ ?_ ?_ ?_
      · rintro K K' hK ⟨e0, h0, h⟩
        exact ⟨e0, h0, fun y hy => h y (hK hy)⟩
      · rintro K K' ⟨e0, h0, h⟩ ⟨e1, h0', h'⟩
        refine ⟨min e0 e1, lt_min h0 h0', fun y hy e he he' => ?_⟩
        rw [lt_min_iff] at he'
        rcases hy with hy | hy
        exacts [h y hy e he he'.1, h' y hy e he he'.2]
      · rintro y ⟨hy, -⟩
        obtain ⟨U, hU, e0, h0, h⟩ := hloc y hy
        exact ⟨U ∩ S, inter_mem (mem_nhdsWithin_of_mem_nhds hU) (mem_nhdsWithin.2 ⟨Set.univ, isOpen_univ, trivial, fun z hz => hz.2.1⟩), e0, h0, h⟩
    obtain ⟨e0, h0, h⟩ := this
    refine ⟨e0 / 2, by linarith, fun ⟨y, a, b, e, c, d, f⟩ => f (h y ⟨a, b⟩ e c (by linarith))⟩
  -- the bad set is semialgebraic
  obtain ⟨D, hD⟩ := sa_det (exists_sum (k ⊕ Unit) (wset_sa tS tG))
  have bad_iff : ∀ r w, pt r w ∈ {x | ∃ z : k ⊕ Unit → ℝ, Sum.elim x z ∈ Wset TS TG} ↔ Bad r w := by
    intro r w
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨a, b, c, d, e⟩ := (wset_iff TS TG r w z).1 hz
      refine ⟨_, (hTS _).2 a, c, z (.inr ()), d, e, ?_⟩
      rw [show (Sum.elim (fun i => z (.inl i)) fun _ => z (.inr ())) = z by funext i; rcases i with i | i <;> rfl]
      exact fun q => b ((hTG _).1 q)
    · rintro ⟨y, a, c, e, d, f, b⟩
      exact ⟨Sum.elim y fun _ => e, (wset_iff TS TG r w _).2 ⟨(hTS y).1 a, fun q => b ((hTG _).2 q), c, d, f⟩⟩
  obtain ⟨R, C, N, hst⟩ := stb_all D
  obtain ⟨w0, w0p, hw0⟩ := small R
  obtain ⟨C', hC'⟩ := exists_nat_gt (1 / w0)
  refine ⟨C + C' + 1, N + 1, by omega, by omega, fun y hy e he he' => ?_⟩
  set r := ∑ i, y i ^ 2 with hr
  have r0 : 0 ≤ r := Finset.sum_nonneg fun i _ => sq_nonneg _
  have p1 : (1 : ℝ) ≤ (1 + r) ^ (N + 1) := one_le_pow₀ (by linarith)
  have cp : (0 : ℝ) < ((C + C' + 1 : ℕ) : ℝ) * (1 + r) ^ (N + 1) := by positivity
  rw [le_div_iff₀ cp] at he'
  by_contra hG
  have hb : Bad r e := ⟨y, hy, le_rfl, e, he, le_rfl, hG⟩
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have hC0' : (0 : ℝ) ≤ C' := Nat.cast_nonneg _
  push_cast at he'
  rcases le_or_gt (R : ℝ) r with h | h
  · obtain ⟨w1, h1, h2⟩ := small r
    -- a common small number
    let w2 := min w1 e
    have h3 : 0 < w2 := lt_min h1 he
    have k1 : (C : ℝ) * (1 + r) ^ N ≤ (C + C' + 1) * (1 + r) ^ (N + 1) := mul_le_mul (by linarith) (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity) (by linarith)
    have k2 : e * ((C : ℝ) * (1 + r) ^ N) ≤ 1 := (mul_le_mul_of_nonneg_left k1 he.le).trans he'
    have k3 : w2 * ((C : ℝ) * (1 + r) ^ N) ≤ 1 := (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans k2
    have := hD (pt r e) (pt r w2) (fun c hc => hst c hc r e w2 h he h3 k2 k3) ((bad_iff r e).2 hb)
    exact h2 (mono le_rfl (min_le_left _ _) ((bad_iff r w2).1 this))
  · refine hw0 (mono h.le ?_ hb)
    rw [div_lt_iff₀ w0p] at hC'
    have : e * (C' : ℝ) ≤ 1 := by
      have : (C' : ℝ) ≤ (C + C' + 1) * (1 + r) ^ (N + 1) := by nlinarith
      exact (mul_le_mul_of_nonneg_left this he.le).trans he'
    by_contra q
    push Not at q
    nlinarith

end PT4.Jl
