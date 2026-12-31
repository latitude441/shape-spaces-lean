/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJointAll.Definable

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
S is any set, g_e(y, t), e in a finite set, are functions on S x R with values in [-1,1]; J(y; a, b) is the sum over e of |g_e(y, b) - g_e(y, a)|.

A uniform number of small steps for a definable family of paths.
`few`: the sets are decided by the signs of finitely many polynomials p(y, t). One of them has different signs at a_i and b_i, so as a polynomial in t it is not 0 and has a root in [a_i, b_i]. The number of roots is at most the degree, and a root is in at most two intervals. `Ww_add`: replace a, b by min(a, u), min(b, u): W(y, u) is the maximum of a continuous function on a fixed compact set. Take the best chain for u; one term is 0; leave this interval out and put [u, u'] at the end.

Notes on the statements. No cited theorem.

=== STATEMENTS
* Ww_max, Ww_ge, Ww_add : A uniform number of small steps for a definable family of paths.
* few : For finitely many definable sets of pairs (y, t) the number of intervals a_1 < b_1 <= a_2 < b_2 <= .. at whose ends one of the sets changes has a bound that does not depend on y.
* Ww_cont : W is continuous.
* root_of : a change of sign gives a root
-/

/-! # Two polygons joint all: jump count

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Filter Topology PT4.Sa

set_option linter.unusedSectionVars false

namespace PT4.Jc

open PT4.Jl (cf)

section few

variable {s : Type}

/-- the polynomial in t -/
noncomputable def pt1 (c : MvPolynomial ((s ⊕ Unit) ⊕ Ralg) ℚ) (y : s → ℝ) : Polynomial ℝ := MvPolynomial.aeval (Sum.elim (Sum.elim (fun i => (Polynomial.C (y i) : Polynomial ℝ)) fun _ => Polynomial.X) fun a => (Polynomial.C (cf a) : Polynomial ℝ)) c

theorem pt1_eval (c : MvPolynomial ((s ⊕ Unit) ⊕ Ralg) ℚ) (y : s → ℝ) (t : ℝ) : (pt1 c y).eval t = MvPolynomial.aeval (Sum.elim (Sum.elim y fun _ => t) cf : (s ⊕ Unit) ⊕ Ralg → ℝ) c := by
  unfold pt1
  induction c using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_eq, IsScalarTower.algebraMap_apply ℚ ℝ (Polynomial ℝ)]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X]; congr 1
    rcases i with (i | i) | i <;> simp

theorem pt1_deg (c : MvPolynomial ((s ⊕ Unit) ⊕ Ralg) ℚ) (y : s → ℝ) : (pt1 c y).natDegree ≤ (MvPolynomial.map (algebraMap ℚ ℝ) c).totalDegree := by
  have := MvPolynomial.aeval_natDegree_le (m := (MvPolynomial.map (algebraMap ℚ ℝ) c).totalDegree) (n := 1) (MvPolynomial.map (algebraMap ℚ ℝ) c) le_rfl (Sum.elim (Sum.elim (fun i => (Polynomial.C (y i) : Polynomial ℝ)) fun _ => Polynomial.X) fun a => (Polynomial.C (cf a) : Polynomial ℝ)) (by
    rintro ((i | i) | i) <;> simp)
  rw [mul_one, MvPolynomial.aeval_map_algebraMap] at this; exact this

/-- a change of sign gives a root -/
theorem root_of {p : Polynomial ℝ} {a b : ℝ} (ab : a ≤ b) (h : ¬ Same (p.eval a) (p.eval b)) : p ≠ 0 ∧ ∃ r ∈ Set.Icc a b, p.eval r = 0 := by
  refine ⟨by rintro rfl; exact h ⟨by simp, by simp⟩, ?_⟩
  by_contra k; push Not at k
  have ha := k a ⟨le_rfl, ab⟩; have hb := k b ⟨ab, le_rfl⟩
  have c : ContinuousOn (fun t => p.eval t) (Set.Icc a b) := p.continuous.continuousOn
  rcases lt_or_gt_of_ne ha with a0 | a0 <;> rcases lt_or_gt_of_ne hb with b0 | b0
  · exact h ⟨iff_of_false ha hb, iff_of_false a0.not_gt b0.not_gt⟩
  · obtain ⟨r, h1, h2⟩ := intermediate_value_Icc ab c ⟨a0.le, b0.le⟩; exact k r h1 h2
  · obtain ⟨r, h1, h2⟩ := intermediate_value_Icc' ab c ⟨b0.le, a0.le⟩; exact k r h1 h2
  · exact h ⟨iff_of_false ha hb, iff_of_true a0 b0⟩

/-- finitely many definable sets of pairs (y, t): the number of intervals with a change is bounded -/
theorem few {ι : Type} [Finite ι] {P : ι → (s ⊕ Unit → ℝ) → Prop} (h : ∀ i, Dn (P i)) :
    ∃ K : ℕ, ∀ (y : s → ℝ) (n : ℕ) (a b : Fin n → ℝ), (∀ i, a i < b i) → (∀ i j, i < j → b i ≤ a j) →
      (∀ i, ∃ e, ¬ (P e (Sum.elim y fun _ => a i) ↔ P e (Sum.elim y fun _ => b i))) → n ≤ K := by
  classical
  choose T hT hP using h
  choose C hC using fun i => sa_det (hT i)
  have := Fintype.ofFinite ι
  let D : Finset (MvPolynomial ((s ⊕ Unit) ⊕ Ralg) ℚ) := Finset.univ.biUnion C
  refine ⟨∑ c ∈ D, 2 * (MvPolynomial.map (algebraMap ℚ ℝ) c).totalDegree, fun y n a b ab ord ch => ?_⟩
  have ex : ∀ i, ∃ c ∈ D, pt1 c y ≠ 0 ∧ ∃ r ∈ Set.Icc (a i) (b i), (pt1 c y).eval r = 0 := fun i => by
    obtain ⟨e, he⟩ := ch i
    by_contra k; push Not at k
    have same : ∀ c ∈ C e, Same (MvPolynomial.aeval (Sum.elim (Sum.elim y fun _ => a i) cf : (s ⊕ Unit) ⊕ Ralg → ℝ) c) (MvPolynomial.aeval (Sum.elim (Sum.elim y fun _ => b i) cf : (s ⊕ Unit) ⊕ Ralg → ℝ) c) := fun c hc => by
      by_contra q
      rw [← pt1_eval, ← pt1_eval] at q
      obtain ⟨q1, r, q2, q3⟩ := root_of (ab i).le q
      exact k c (Finset.mem_biUnion.2 ⟨e, Finset.mem_univ _, hc⟩) q1 r q2 q3
    refine he ?_
    rw [hP, hP]
    exact ⟨hC e _ _ same, hC e _ _ fun c hc => (same c hc).symm⟩
  choose c cD c0 r hr r0 using ex
  let φ : Fin n → Σ _ : MvPolynomial ((s ⊕ Unit) ⊕ Ralg) ℚ, ℝ × Bool := fun i => ⟨c i, r i, decide (r i = a i)⟩
  have inj : Function.Injective φ := by
    have key : ∀ i j, i < j → φ i ≠ φ j := fun i j hij q => by
      have q1 : r i = r j := by have := congrArg (fun z => z.2.1) q; exact this
      have q2 : decide (r i = a i) = decide (r j = a j) := congrArg (fun z => z.2.2) q
      have e1 : r j = a j := le_antisymm (by rw [← q1]; exact (hr i).2.trans (ord i j hij)) (hr j).1
      have e2 : r i = a i := by simpa [e1] using q2
      have := ab i; have := ord i j hij
      linarith
    intro i j q
    rcases lt_trichotomy i j with k | k | k
    exacts [absurd q (key i j k), k, absurd q.symm (key j i k)]
  let R : Finset (Σ _ : MvPolynomial ((s ⊕ Unit) ⊕ Ralg) ℚ, ℝ × Bool) := D.sigma fun c => (pt1 c y).roots.toFinset ×ˢ Finset.univ
  have sub : Finset.univ.image φ ⊆ R := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    refine Finset.mem_sigma.2 ⟨cD i, Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (c0 i)]; exact r0 i
  calc n = (Finset.univ.image φ).card := by rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
    _ ≤ R.card := Finset.card_le_card sub
    _ = ∑ c ∈ D, (pt1 c y).roots.toFinset.card * 2 := by
      rw [Finset.card_sigma]; exact Finset.sum_congr rfl fun c _ => by rw [Finset.card_product]; rfl
    _ ≤ _ := Finset.sum_le_sum fun c _ => by
      have h1 := Multiset.toFinset_card_le (pt1 c y).roots
      have h2 := Polynomial.card_roots' (pt1 c y)
      have h3 := pt1_deg c y
      omega

end few

/-! ## 2. The maximum over the chains -/
/-- the chains of n intervals in [0,1] -/
def Chn (n : ℕ) : Set (Fin n ⊕ Fin n → ℝ) := {p | (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ (∀ i, p (.inl i) ≤ p (.inr i)) ∧ ∀ i j, i < j → p (.inr i) ≤ p (.inl j)}

theorem chn_compact (n : ℕ) : IsCompact (Chn n) := by
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : Fin n ⊕ Fin n => isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_ fun p hp i _ => hp.1 i
  have e : Chn n = (⋂ i, {p | 0 ≤ p i}) ∩ (⋂ i, {p | p i ≤ 1}) ∩ (⋂ i : Fin n, {p | p (.inl i) ≤ p (.inr i)}) ∩ ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i < j, {p : Fin n ⊕ Fin n → ℝ | p (.inr i) ≤ p (.inl j)} := by
    ext p; simp only [Chn, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, forall_and, and_assoc]
  rw [e]
  refine (((isClosed_iInter fun i => ?_).inter (isClosed_iInter fun i => ?_)).inter (isClosed_iInter fun i => ?_)).inter (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_)
  · exact isClosed_le continuous_const (continuous_apply i)
  · exact isClosed_le (continuous_apply i) continuous_const
  · exact isClosed_le (continuous_apply _) (continuous_apply _)
  · exact isClosed_le (continuous_apply _) (continuous_apply _)

theorem chn_zero (n : ℕ) : (0 : Fin n ⊕ Fin n → ℝ) ∈ Chn n := ⟨fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => le_rfl, fun _ _ _ => le_rfl⟩

theorem chn_min {n : ℕ} {p : Fin n ⊕ Fin n → ℝ} (h : p ∈ Chn n) {u : ℝ} (u0 : 0 ≤ u) : (fun i => min (p i) u) ∈ Chn n :=
  ⟨fun i => ⟨le_min (h.1 i).1 u0, (min_le_left _ _).trans (h.1 i).2⟩, fun i => min_le_min_right _ (h.2.1 i), fun i j hij => min_le_min_right _ (h.2.2 i j hij)⟩

section W

variable {S : Type} {ι : Type} [Fintype ι] (g : ι → S → ℝ → ℝ) (ε : ℝ)

/-- the jump -/
def Jm (y : S) (a b : ℝ) : ℝ := ∑ e, |g e y b - g e y a|

/-- the value of a chain, cut at u -/
noncomputable def Ph (n : ℕ) (y : S) (u : ℝ) (p : Fin n ⊕ Fin n → ℝ) : ℝ := ∑ i, max (Jm g y (min (p (.inl i)) u) (min (p (.inr i)) u) - ε) 0

noncomputable def Ww (n : ℕ) (y : S) (u : ℝ) : ℝ := sSup (Ph g ε n y u '' Chn n)

variable {g ε}

theorem Ph_nn (n : ℕ) (y : S) (u : ℝ) (p) : 0 ≤ Ph g ε n y u p := Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem Jm_le (gb : ∀ e y t, |g e y t| ≤ 1) (y : S) (a b : ℝ) : Jm g y a b ≤ 2 * Fintype.card ι := by
  unfold Jm
  calc _ ≤ ∑ _e : ι, (2 : ℝ) := Finset.sum_le_sum fun e _ => by
        have h1 := abs_le.1 (gb e y a); have h2 := abs_le.1 (gb e y b); rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    _ = _ := by simp [mul_comm]

theorem Ph_le (e0 : 0 ≤ ε) (gb : ∀ e y t, |g e y t| ≤ 1) (n : ℕ) (y : S) (u : ℝ) (p) : Ph g ε n y u p ≤ n * (2 * Fintype.card ι) := by
  unfold Ph
  calc _ ≤ ∑ _i : Fin n, (2 * Fintype.card ι : ℝ) := Finset.sum_le_sum fun i _ => max_le (by have := Jm_le gb y (min (p (.inl i)) u) (min (p (.inr i)) u); linarith) (by positivity)
    _ = _ := by simp

variable [TopologicalSpace S]

theorem Ph_cont (gc : ∀ e, Continuous fun p : S × ℝ => g e p.1 p.2) (n : ℕ) : Continuous fun q : (S × ℝ) × (Fin n ⊕ Fin n → ℝ) => Ph g ε n q.1.1 q.1.2 q.2 := by
  unfold Ph Jm
  have a : ∀ j, Continuous fun q : (S × ℝ) × (Fin n ⊕ Fin n → ℝ) => (q.1.1, min (q.2 j) q.1.2) := fun j => by fun_prop
  refine continuous_finsetSum _ fun i _ => Continuous.max (Continuous.sub (continuous_finsetSum _ fun e _ => Continuous.abs (Continuous.sub ?_ ?_)) continuous_const) continuous_const
  · exact (gc e).comp (a (.inr i))
  · exact (gc e).comp (a (.inl i))

theorem Ww_cont (gc : ∀ e, Continuous fun p : S × ℝ => g e p.1 p.2) (n : ℕ) : Continuous fun q : S × ℝ => Ww g ε n q.1 q.2 :=
  (chn_compact n).continuous_sSup (f := fun q : S × ℝ => Ph g ε n q.1 q.2) (Ph_cont gc n)

theorem Ww_max' (gc : ∀ e, Continuous fun p : S × ℝ => g e p.1 p.2) (n : ℕ) (y : S) (u : ℝ) : ∃ p ∈ Chn n, sSup (Ph g ε n y u '' Chn n) = Ph g ε n y u p ∧ ∀ q ∈ Chn n, Ph g ε n y u q ≤ Ph g ε n y u p := by
  have d : Continuous fun p : Fin n ⊕ Fin n → ℝ => (((y, u), p) : (S × ℝ) × (Fin n ⊕ Fin n → ℝ)) := by fun_prop
  have c : Continuous (Ph g ε n y u) := by
    have e := (Ph_cont (g := g) (ε := ε) gc n).comp d
    simpa only [Function.comp_def] using e
  have ne : (Chn n).Nonempty := ⟨0, chn_zero n⟩
  have co : ContinuousOn (Ph g ε n y u) (Chn n) := c.continuousOn
  generalize Ph g ε n y u = φ at c co ⊢
  obtain ⟨p, hp, h⟩ := IsCompact.exists_isMaxOn (chn_compact n) ne co
  have h' : ∀ q ∈ Chn n, φ q ≤ φ p := isMaxOn_iff.1 h
  refine ⟨p, hp, ?_, h'⟩
  refine IsGreatest.csSup_eq ⟨⟨p, hp, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩; exact h' q hq

theorem Ww_max (gc : ∀ e, Continuous fun p : S × ℝ => g e p.1 p.2) (n : ℕ) (y : S) (u : ℝ) : ∃ p ∈ Chn n, Ww g ε n y u = Ph g ε n y u p ∧ ∀ q ∈ Chn n, Ph g ε n y u q ≤ Ph g ε n y u p := Ww_max' gc n y u

theorem Ww_ge (gc : ∀ e, Continuous fun p : S × ℝ => g e p.1 p.2) {n : ℕ} (y : S) (u : ℝ) {q} (hq : q ∈ Chn n) : Ph g ε n y u q ≤ Ww g ε n y u := by
  obtain ⟨p, -, h1, h2⟩ := Ww_max (ε := ε) gc n y u
  rw [h1]; exact h2 q hq

/-- the maximum over the chains in [0, u] grows by the jump: one term of n + 1 is 0 -/
theorem Ww_add (gc : ∀ e, Continuous fun p : S × ℝ => g e p.1 p.2) {n : ℕ} (y : S)
    (few : ∀ p ∈ Chn (n + 1), ∃ i, Jm g y (p (.inl i)) (p (.inr i)) ≤ ε) {u u' : ℝ} (u0 : 0 ≤ u) (uu : u ≤ u') (u1 : u' ≤ 1) :
    Ww g ε (n + 1) y u + max (Jm g y u u' - ε) 0 ≤ Ww g ε (n + 1) y u' := by
  obtain ⟨p0, hp0, h1, -⟩ := Ww_max (ε := ε) gc (n + 1) y u
  set p := fun i => min (p0 i) u with hp
  have hpC : p ∈ Chn (n + 1) := chn_min hp0 u0
  have pu : ∀ i, p i ≤ u := fun i => min_le_right _ _
  obtain ⟨i0, hi0⟩ := few p hpC
  let q : Fin (n + 1) ⊕ Fin (n + 1) → ℝ := Sum.elim (Fin.snoc (α := fun _ => ℝ) (fun i => p (.inl (i0.succAbove i))) u) (Fin.snoc (α := fun _ => ℝ) (fun i => p (.inr (i0.succAbove i))) u')
  have q1 : ∀ i : Fin n, q (.inl i.castSucc) = p (.inl (i0.succAbove i)) := fun i => by simp only [q, Sum.elim_inl, Sum.elim_inr, Fin.snoc_castSucc]
  have q2 : ∀ i : Fin n, q (.inr i.castSucc) = p (.inr (i0.succAbove i)) := fun i => by simp only [q, Sum.elim_inl, Sum.elim_inr, Fin.snoc_castSucc]
  have q3 : q (.inl (Fin.last n)) = u := by simp only [q, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last]
  have q4 : q (.inr (Fin.last n)) = u' := by simp only [q, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last]
  have hq : q ∈ Chn (n + 1) := by
    refine ⟨?_, fun i => ?_, fun i j hij => ?_⟩
    · rintro (i | i)
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [q3]; exact ⟨u0, uu.trans u1⟩
        · rw [q1]; exact hpC.1 _
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [q4]; exact ⟨u0.trans uu, u1⟩
        · rw [q2]; exact hpC.1 _
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [q3, q4]; exact uu
      · rw [q1, q2]; exact hpC.2.1 _
    · revert hij
      refine Fin.lastCases (fun h => ?_) (fun i => ?_) i
      · exact absurd h (Fin.le_last _).not_gt
      · refine Fin.lastCases (fun _ => ?_) (fun j hij => ?_) j
        · rw [q2, q3]; exact pu _
        · rw [q2, q1]; exact hpC.2.2 _ _ (i0.strictMono_succAbove (Fin.castSucc_lt_castSucc_iff.1 hij))
  refine le_trans (le_of_eq ?_) (Ww_ge gc y u' hq)
  have t1 : Ph g ε (n + 1) y u p0 = ∑ i, max (Jm g y (p (.inl i)) (p (.inr i)) - ε) 0 := rfl
  have t2 : Ph g ε (n + 1) y u' q = ∑ i, max (Jm g y (q (.inl i)) (q (.inr i)) - ε) 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have le : ∀ i, q i ≤ u' := by
      rintro (i | i)
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [q3]; exact uu
        · rw [q1]; exact (pu _).trans uu
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [q4]
        · rw [q2]; exact (pu _).trans uu
    rw [min_eq_left (le _), min_eq_left (le _)]
  rw [h1, t1, t2, Fin.sum_univ_succAbove _ i0, max_eq_right (by linarith), zero_add, Fin.sum_univ_castSucc, q3, q4]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [q1, q2]

end W

end PT4.Jc
