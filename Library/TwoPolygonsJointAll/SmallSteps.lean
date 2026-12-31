/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJointAll.StepNumber
public import Library.TwoPolygonsJointAll.NullDefs
public import Library.TwoPolygonsJointAll.StepDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Small explicit steps along a semialgebraic null-homotopy, S not compact.
Let K be the homotopy from c to M. Its nine entries are definable, continuous and bounded by 1. `osc_steps` gives continuous definable u_0 = 0, .., u_m = 1 on S with m independent of y such that each entry of Q_k(y) = K(u_k(y), y) moves by less than e/4 from k to k + 1. Approx gives explicit functions near the entries of Q_k, and ExplSO explicit maps Q'_k to SO(3) near Q_k. Put R_0 = a constant matrix of SO(3) near c with algebraic entries, R_m = M, R_k = Q'_k else. Neighbours differ by less than e in each entry, so R_k^-1 R_(k+1) is in U by StepU.

Notes on the statements. `SmallStepsS`, `NullS` and `Approx` are the posted texts. The empty S is included. No cited theorem: Approx is a hypothesis inside SmallStepsS.

=== STATEMENTS
* smallStepsS_of, grfT_df, grfT_to : Small explicit steps along a semialgebraic null-homotopy, S not compact.
* alg_near : Matrices of SO(3) with algebraic entries are dense
-/

/-! # Two polygons joint all: small steps

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jc

open PT4.Dm PT4.Fp

section grfT

variable {k : Type} {S : Set (k → ℝ)}

theorem mem_grfT {f : ℝ → S → ℝ} {z : k ⊕ Unit → ℝ} {w : Unit → ℝ} : Sum.elim z w ∈ GrfT f ↔ ∃ h : (fun i => z (.inl i)) ∈ S, z (.inr ()) ∈ Set.Icc (0 : ℝ) 1 ∧ w () = f (z (.inr ())) ⟨_, h⟩ := by
  constructor
  · rintro ⟨y, t, ht, e⟩
    have e1 : z = Sum.elim y.1 fun _ => t := funext fun i => congrFun e (.inl i)
    have e2 : w () = f t y := congrFun e (.inr ())
    subst e1
    exact ⟨y.2, ht, e2⟩
  · rintro ⟨h, ht, e⟩
    refine ⟨⟨_, h⟩, _, ht, ?_⟩
    funext i; rcases i with (i | i) | i
    exacts [rfl, rfl, e]

theorem grfT_df {f : ℝ → S → ℝ} (h : SAlg (GrfT f)) : ∃ f' : (k ⊕ Unit → ℝ) → ℝ, DF f' ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : S, f' (Sum.elim y.1 fun _ => t) = f t y := by
  classical
  let f' : (k ⊕ Unit → ℝ) → ℝ := fun z => if q : (fun i => z (.inl i)) ∈ S ∧ z (.inr ()) ∈ Set.Icc (0 : ℝ) 1 then f (z (.inr ())) ⟨_, q.1⟩ else 0
  refine ⟨f', ?_, fun t ht y => dite_eq_left (⟨y.2, ht⟩ : (fun i => (Sum.elim y.1 fun _ => t : k ⊕ Unit → ℝ) (.inl i)) ∈ S ∧ (Sum.elim y.1 fun _ => t : k ⊕ Unit → ℝ) (.inr ()) ∈ Set.Icc (0 : ℝ) 1)⟩
  have d := dn_of h
  have w : DF fun x : (k ⊕ Unit) ⊕ Unit → ℝ => x (.inr ()) := DF.crd _
  refine DF.of (d.or ((d.ex.sub Sum.inl).not.and (Dn.eq w (DF.rat 0)))) fun z w => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, Rat.cast_zero]
  by_cases q : (fun i => z (.inl i)) ∈ S ∧ z (.inr ()) ∈ Set.Icc (0 : ℝ) 1
  · have e : f' z = f (z (.inr ())) ⟨_, q.1⟩ := dite_eq_left q
    rw [e]
    constructor
    · rintro rfl; exact .inl (mem_grfT.2 ⟨q.1, q.2, rfl⟩)
    · rintro (r | ⟨r, -⟩)
      · obtain ⟨_, _, r⟩ := mem_grfT.1 r; exact r
      · exact absurd ⟨fun _ => _, mem_grfT.2 ⟨q.1, q.2, rfl⟩⟩ r
  · have e : f' z = 0 := dite_eq_right q
    rw [e]
    constructor
    · rintro rfl; exact .inr ⟨fun ⟨t, r⟩ => by obtain ⟨r1, r2, _⟩ := mem_grfT.1 r; exact q ⟨r1, r2⟩, rfl⟩
    · rintro (r | ⟨-, r⟩)
      · obtain ⟨r1, r2, _⟩ := mem_grfT.1 r; exact absurd ⟨r1, r2⟩ q
      · exact r

theorem grfT_to (hS : Dn fun y => y ∈ S) {f : ℝ → S → ℝ} {f' : (k ⊕ Unit → ℝ) → ℝ} (h : DF f') (e : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : S, f' (Sum.elim y.1 fun _ => t) = f t y) : SAlg (GrfT f) := by
  have t : DF fun x : (k ⊕ Unit) ⊕ Unit → ℝ => x (.inl (.inr ())) := DF.crd _
  refine dn_to (((hS.sub fun i => .inl (.inl i)).and (((Dn.le (DF.rat 0) t).and (Dn.le t (DF.rat 1))).and h)).congr fun z => ?_)
  simp only [Rat.cast_zero, Rat.cast_one]
  have ez : z = Sum.elim (fun i => z (.inl i)) fun _ => z (.inr ()) := by funext i; rcases i with i | i <;> rfl
  have e1 : ∀ h : (fun i => z (.inl (.inl i))) ∈ S, z (.inl (.inr ())) ∈ Set.Icc (0 : ℝ) 1 → f' (fun i => z (.inl i)) = f (z (.inl (.inr ()))) ⟨_, h⟩ := fun h h1 => by
    rw [← e _ h1]; congr 1; funext i; rcases i with i | i <;> rfl
  constructor
  · intro q
    rw [ez] at q; obtain ⟨h1, h2, h3⟩ := mem_grfT.1 q
    exact ⟨h1, h2, h3.trans (e1 h1 h2).symm⟩
  · rintro ⟨h1, h2, h3⟩
    rw [ez]; exact mem_grfT.2 ⟨h1, h2, h3.trans (e1 h1 h2)⟩

end grfT

/-! ## Algebraic points -/
theorem expl_alg {s : Type} {E H : Finset (MvPolynomial s ℚ)} {f : Basic E H → ℝ} (h : Expl E H f) {y : Basic E H} (hy : ∀ i, IsAlgebraic ℚ (y.1 i)) : IsAlgebraic ℚ (f y) := by
  have ha : ∀ p : MvPolynomial s ℚ, IsAlgebraic ℚ (ev y.1 p) := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => rw [ev_C]; exact isAlgebraic_algebraMap (A := ℝ) a
    | add p q hp hq => rw [ev_add]; exact hp.add hq
    | mul_X p i hp => rw [ev_mul, ev_X]; exact hp.mul (hy i)
  induction h with
  | reg h => obtain ⟨p, q, h⟩ := h; rw [(h y).2, div_eq_mul_inv]; exact (ha p).mul (ha q).inv
  | con h => exact h
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | inv _ _ a => exact a.inv
  | sqrt _ h0 a => refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_; rw [Real.sq_sqrt (h0 y).le]; exact a

/-- matrices of SO(3) with algebraic entries are dense -/
theorem alg_near (hX : ExplSO) (c : SO3) {e : ℝ} (e0 : 0 < e) : ∃ c' : SO3, (∀ i j, IsAlgebraic ℚ (c'.1 i j)) ∧ NearM e c'.1 c.1 := by
  obtain ⟨d, d0, h⟩ := hX e e0
  have ex : ∀ i j, ∃ q : ℚ, |(q : ℝ) - c.1 i j| < d := fun i j => by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show c.1 i j - d < c.1 i j + d by linarith)
    exact ⟨q, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  choose q hq using ex
  obtain ⟨Q, h1, h2⟩ := h Empty (∅ : Finset (MvPolynomial Empty ℚ)) ∅ (fun _ i j => (q i j : ℝ)) (fun _ => c) (fun i j => .con (isAlgebraic_algebraMap (A := ℝ) (q i j))) fun _ i j => hq i j
  let y : Basic (∅ : Finset (MvPolynomial Empty ℚ)) ∅ := ⟨fun i => i.elim, fun p hp => absurd hp (Finset.notMem_empty p), fun p hp => absurd hp (Finset.notMem_empty p)⟩
  exact ⟨Q y, fun i j => expl_alg (h1 i j) fun i => i.elim, h2 y⟩

theorem so3_abs (A : SO3) (i j : Fin 3) : |A.1 i j| ≤ 1 := by
  have h := (Matrix.mem_specialOrthogonalGroup_iff.1 A.2).1
  exact entry_norm_bound_of_unitary (𝕜 := ℝ) h i j

theorem near_tri {a b c e e' : ℝ} (h : |a - b| < e) (h' : |b - c| < e') : |a - c| < e + e' := by
  rw [abs_lt]; constructor <;> linarith [(abs_lt.1 h).1, (abs_lt.1 h).2, (abs_lt.1 h').1, (abs_lt.1 h').2]

/-! ## The steps -/
theorem smallStepsS_of (hU0 : StepU) (hX : ExplSO) : SmallStepsS := by
  classical
  intro hA s _ E H cl M hM ⟨c, K, K1, K2, K3, K4⟩ U hU
  obtain ⟨e, e0, hstep⟩ := hU0 U hU
  obtain ⟨d, d0, hx⟩ := hX (e / 4) (by linarith)
  obtain ⟨ε, ε0, hε⟩ := exists_rat_btwn (show (0 : ℝ) < e / 8 by linarith)
  have ε0' : (0 : ℚ) < ε := by exact_mod_cast ε0
  choose f' hf' ef using fun i j => grfT_df (K2 i j)
  let cp : ℝ → ℝ := fun t => max 0 (min t 1)
  have cp01 : ∀ t, cp t ∈ Set.Icc (0 : ℝ) 1 := fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have cpe : ∀ t ∈ Set.Icc (0 : ℝ) 1, cp t = t := fun t ht => by simp only [cp]; rw [min_eq_left ht.2, max_eq_right ht.1]
  let G : Fin 3 × Fin 3 → (s ⊕ Unit → ℝ) → ℝ := fun q z => max (-1) (min (f' q.1 q.2 (Sum.elim (fun i => z (.inl i)) fun _ => cp (z (.inr ())))) 1)
  have Gd : ∀ q, DF (G q) := fun q => by
    have h1 := (hf' q.1 q.2).comp (f := Sum.elim (fun i (z : s ⊕ Unit → ℝ) => z (.inl i)) fun _ z => cp (z (.inr ()))) (by
      rintro (i | i)
      · exact DF.crd _
      · have := (DF.rat (k := s ⊕ Unit) 0).max ((DF.crd (.inr ())).min (DF.rat 1))
        simp only [Rat.cast_zero, Rat.cast_one] at this
        exact this)
    have e' : (fun z : s ⊕ Unit → ℝ => f' q.1 q.2 (Sum.elim (fun i => z (.inl i)) fun _ => cp (z (.inr ())))) = fun z => f' q.1 q.2 fun i => (Sum.elim (fun i (z : s ⊕ Unit → ℝ) => z (.inl i)) fun _ z => cp (z (.inr ())) : s ⊕ Unit → (s ⊕ Unit → ℝ) → ℝ) i z := by
      funext z; congr 1; funext i; rcases i with i | i <;> rfl
    rw [← e'] at h1
    have := (DF.rat (k := s ⊕ Unit) (-1)).max (h1.min (DF.rat 1))
    simpa only [Rat.cast_neg, Rat.cast_one] using this
  have Gb : ∀ q z, |G q z| ≤ 1 := fun q z => abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have Gv : ∀ q (y : Basic E H) t, cu G (Basic E H) q y t = (K (cp t) y).1 q.1 q.2 := fun q y t => by
    show max (-1) (min (f' q.1 q.2 (Sum.elim y.1 fun _ => cp t)) 1) = _
    rw [ef q.1 q.2 _ (cp01 t) y]
    have := abs_le.1 (so3_abs (K (cp t) y) q.1 q.2)
    rw [min_eq_left this.2, max_eq_right this.1]
  have ent : ∀ i j, Continuous fun A : SO3 => A.1 i j := fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  have cpc : Continuous cp := continuous_const.max (continuous_id.min continuous_const)
  have Gc : ∀ q, Continuous fun p : Basic E H × ℝ => cu G (Basic E H) q p.1 p.2 := fun q => by
    simp only [Gv]
    have : Continuous fun p : Basic E H × ℝ => K (cp p.2) p.1 := K1.comp_continuous (f := fun p : Basic E H × ℝ => (cp p.2, p.1)) ((cpc.comp continuous_snd).prodMk continuous_fst) fun p => ⟨cp01 _, trivial⟩
    exact (ent q.1 q.2).comp this
  obtain ⟨m, u, uc, ud, u01, u0, um, uj⟩ := osc_steps (basic_dn E H) Gd Gb Gc ε0'
  let Q : ℕ → Basic E H → SO3 := fun k y => K (u k y) y
  have Qv : ∀ k y i j, (Q k y).1 i j = cu G (Basic E H) (i, j) y (u k y) := fun k y i j => by rw [Gv, cpe _ (u01 k y)]
  have Q0 : ∀ y, Q 0 y = c := fun y => by simp only [Q]; rw [u0]; exact K3 y
  have Qm : ∀ y, Q m y = M y := fun y => by simp only [Q]; rw [um]; exact K4 y
  have Qs : ∀ k < m, ∀ y, NearM (e / 4) (Q k y).1 (Q (k + 1) y).1 := fun k hk y i j => by
    have h1 := uj k hk y
    have h2 : |cu G (Basic E H) (i, j) y (u (k + 1) y) - cu G (Basic E H) (i, j) y (u k y)| ≤ Jm (cu G (Basic E H)) y (u k y) (u (k + 1) y) :=
      Finset.single_le_sum (f := fun q => |cu G (Basic E H) q y (u (k + 1) y) - cu G (Basic E H) q y (u k y)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (i, j))
    rw [Qv, Qv, abs_sub_comm]; linarith
  have Qe : ∀ k i j, ∃ a : Basic E H → ℝ, Expl E H a ∧ ∀ y, |a y - (Q k y).1 i j| < d := fun k i j => by
    refine hA s E H cl (fun y => (Q k y).1 i j) ?_ (fun y => so3_abs _ _ _) ?_ d d0
    · simp only [Qv]; exact (Gc (i, j)).comp (continuous_id.prodMk (uc k))
    · obtain ⟨u', h1, h2⟩ := ud k
      have := (Gd (i, j)).comp (f := Sum.elim (fun i (z : s → ℝ) => z i) fun _ => u') (by rintro (i | i); exacts [DF.crd _, h1])
      refine grf_to (basic_dn E H) this fun y => ?_
      rw [Qv, ← h2]
      have q : (fun a => (Sum.elim (fun i (z : s → ℝ) => z i) fun _ => u' : s ⊕ Unit → (s → ℝ) → ℝ) a y.1) = Sum.elim y.1 fun _ => u' y.1 := funext fun a => by rcases a with a | a <;> rfl
      rw [q]; rfl
  choose A A1 A2 using Qe
  have Q'e : ∀ k, ∃ Q' : Basic E H → SO3, (∀ i j, Expl E H fun y => (Q' y).1 i j) ∧ ∀ y, NearM (e / 4) (Q' y).1 (Q k y).1 := fun k =>
    hx s E H (fun y i j => A k i j y) (Q k) (fun i j => A1 k i j) fun y i j => A2 k i j y
  choose Q' q1 q2 using Q'e
  obtain ⟨c', c1, c2⟩ := alg_near hX c (show (0 : ℝ) < e / 4 by linarith)
  let R : ℕ → Basic E H → SO3 := fun k => if k = 0 then fun _ => c' else if k = m then M else Q' k
  have R0 : R 0 = fun _ => c' := ite_eq_left rfl
  have Rn : ∀ k y, NearM (e / 4) (R k y).1 (Q k y).1 := fun k y => by
    by_cases h0 : k = 0
    · subst h0; rw [R0, Q0]; exact c2
    · by_cases h1 : k = m
      · have : R k = M := by simp only [R]; rw [ite_eq_right h0, ite_eq_left h1]
        rw [this, h1, Qm]; intro i j; rw [sub_self, abs_zero]; linarith
      · have : R k = Q' k := by simp only [R]; rw [ite_eq_right h0, ite_eq_right h1]
        rw [this]; exact q2 k y
  refine ⟨c', m, fun k => R k.1, c1, fun k i j => ?_, fun y => by show R 0 y = c'; rw [R0], fun y => ?_, fun k y => hstep _ _ fun i j => ?_⟩
  · show Expl E H fun y => (R k.1 y).1 i j
    by_cases h0 : k.1 = 0
    · rw [h0, R0]; exact .con (c1 i j)
    · by_cases h1 : k.1 = m
      · have : R k.1 = M := by simp only [R]; rw [ite_eq_right h0, ite_eq_left h1]
        rw [this]; exact hM i j
      · have : R k.1 = Q' k.1 := by simp only [R]; rw [ite_eq_right h0, ite_eq_right h1]
        rw [this]; exact q1 _ i j
  · show R m y = M y
    have m0 : m ≠ 0 := by rintro rfl; have := (u0 y).symm.trans (um y); norm_num at this
    simp [R, m0]
  · show |(R k.1 y).1 i j - (R (k.1 + 1) y).1 i j| < e
    have a1 := Rn k.1 y i j
    have a2 := Qs k.1 k.2 y i j
    have a3 := Rn (k.1 + 1) y i j
    rw [abs_sub_comm] at a3
    have := near_tri (near_tri a1 a2) a3
    linarith

end PT4.Jc
