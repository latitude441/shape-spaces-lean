/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJointAll.ClosedSets

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

APPROXIMATION BY EXPLICIT FUNCTIONS, with no cited theorem.

(1) `sep`: let A, B be closed and disjoint, A = union over i of { p >= 0 for p in P_i }, B semialgebraic. For y in B and each i there is p in P_i with p(y) < 0; by `smallFun` for the set { (y,e) : for each i there is p in P_i with p(y) + e < 0 } there is d(y) = 1/(C (1 + |y|^2)^N) with: for y in B and each i some p in P_i has p(y) < - d(y). Let phi_p = (1 + u/sqrt(u^2 + v^2))/2 with u = p + d/2, v = d/(2M). Then 0 <= phi_p <= 1; phi_p >= 1 - 1/M where p >= 0; phi_p <= 1/M where p < - d (`stp`). F = 1 - prod_i (1 - prod_(p in P_i) phi_p). On A one factor prod phi_p is >= 1 - |P_i|/M, so F >= 1 - n/M; on B each such factor is <= 1/M, so F <= m/M. F is explicit, because v > 0.
(2) `approx`: c_k = -1 + 2k/N; F_k is near 1 on {f >= c_(k+1)} and near 0 on {f <= c_k}, these sets are closed (S is closed), disjoint and semialgebraic (projection of the graph). f' = -1 + (2/N) sum F_k has |f' - f| <= 2/N + 2 eta'.

Notes on the statements. S need not be compact and can be empty.

=== STATEMENTS
* approx : APPROXIMATION BY EXPLICIT FUNCTIONS, with no cited theorem.
* ex_poly : a polynomial over the real algebraic numbers is explicit
-/

/-! # Two polygons joint all: approximation

An extract: this file holds only a part of the declarations of a larger file. -/

open MvPolynomial Filter Topology

namespace PT4.Jx

open PT4.Jc PT4.Sa PT4.Jl PT4.Ari

section

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)}

/-! ## 1. Explicit functions -/
theorem ex_q (q : ℚ) : Expl E H fun _ => (q : ℝ) := .con (isAlgebraic_algebraMap q)

theorem ex_n (n : ℕ) : Expl E H fun _ => (n : ℝ) := by
  have := ex_q (E := E) (H := H) n
  simpa using this

theorem ex_1 : Expl E H fun _ => (1 : ℝ) := by
  have := ex_n (E := E) (H := H) 1
  simpa using this

theorem ex_co (i : s) : Expl E H fun y => y.1 i := .reg ⟨X i, 1, fun y => by simp [ev]⟩

theorem ex_sum {ι : Type} (T : Finset ι) (f : ι → Basic E H → ℝ) (h : ∀ i ∈ T, Expl E H (f i)) : Expl E H fun y => ∑ i ∈ T, f i y := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using ex_q (E := E) (H := H) 0
  | insert a T ha ih =>
    simp only [Finset.sum_insert ha]
    exact .add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem ex_prod {ι : Type} (T : Finset ι) (f : ι → Basic E H → ℝ) (h : ∀ i ∈ T, Expl E H (f i)) : Expl E H fun y => ∏ i ∈ T, f i y := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using ex_q (E := E) (H := H) 1
  | insert a T ha ih =>
    simp only [Finset.prod_insert ha]
    exact .mul (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem ex_pow {f : Basic E H → ℝ} (h : Expl E H f) (n : ℕ) : Expl E H fun y => f y ^ n := by
  simpa using ex_prod (Finset.range n) (fun _ => f) fun _ _ => h

/-- a polynomial over the real algebraic numbers is explicit -/
theorem ex_poly (p : MvPolynomial s Ralg) : Expl E H fun y => (aeval y.1 p : ℝ) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have ha : IsAlgebraic ℚ (a : ℝ) := mem_algebraicClosure_iff.1 a.2
    have := Expl.con (E := E) (H := H) ha
    convert this using 2
    rw [aeval_C]; rfl
  | add p q hp hq => simpa using Expl.add hp hq
  | mul_X p i hp => simpa using Expl.mul hp (ex_co i)

/-! ## 2. The step -/
theorem stp {u v M : ℝ} (v0 : 0 < v) (hM : 1 ≤ M) (h : M * v ≤ u) : 1 - 1 / M ≤ u / √(u ^ 2 + v ^ 2) ∧ u / √(u ^ 2 + v ^ 2) ≤ 1 := by
  have M0 : 0 < M := by linarith
  have u0 : 0 < u := (mul_pos M0 v0).trans_le h
  have r0 : 0 < √(u ^ 2 + v ^ 2) := Real.sqrt_pos.2 (by positivity)
  have r1 : u ≤ √(u ^ 2 + v ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg v])
  have r2 : √(u ^ 2 + v ^ 2) ≤ u + v := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  refine ⟨?_, (div_le_one r0).2 r1⟩
  rw [le_div_iff₀ r0]
  have hv : v ≤ u / M := by rw [le_div_iff₀ M0]; linarith
  have i0 : 0 ≤ 1 - 1 / M := by rw [sub_nonneg, div_le_one M0]; exact hM
  calc (1 - 1 / M) * √(u ^ 2 + v ^ 2) ≤ (1 - 1 / M) * (u + u / M) := mul_le_mul_of_nonneg_left (by linarith) i0
    _ = u - u * (1 / M) ^ 2 := by field_simp; ring
    _ ≤ u := by have := mul_nonneg u0.le (sq_nonneg (1 / M)); linarith

/-- the step function of a number p with the width d -/
noncomputable def phi (M p d : ℝ) : ℝ := (1 + (p + d / 2) / √((p + d / 2) ^ 2 + (d / (2 * M)) ^ 2)) / 2

theorem phi_bd {M p d : ℝ} (hM : 1 ≤ M) (d0 : 0 < d) : (0 ≤ phi M p d ∧ phi M p d ≤ 1) ∧ (0 ≤ p → 1 - 1 / M ≤ phi M p d) ∧ (p + d < 0 → phi M p d ≤ 1 / M) := by
  have M0 : 0 < M := by linarith
  have v0 : 0 < d / (2 * M) := by positivity
  have e : M * (d / (2 * M)) = d / 2 := by field_simp
  have i0 : 0 ≤ 1 / M := by positivity
  have i1 : 1 / M ≤ 1 := (div_le_one M0).2 hM
  unfold phi
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · have r0 : 0 < √((p + d / 2) ^ 2 + (d / (2 * M)) ^ 2) := Real.sqrt_pos.2 (by positivity)
    have a : |p + d / 2| ≤ √((p + d / 2) ^ 2 + (d / (2 * M)) ^ 2) := Real.abs_le_sqrt (by linarith [sq_nonneg (d / (2 * M))])
    obtain ⟨a1, a2⟩ := abs_le.1 a
    have b1 : -1 ≤ (p + d / 2) / √((p + d / 2) ^ 2 + (d / (2 * M)) ^ 2) := by rw [le_div_iff₀ r0]; linarith
    have b2 : (p + d / 2) / √((p + d / 2) ^ 2 + (d / (2 * M)) ^ 2) ≤ 1 := by rw [div_le_iff₀ r0]; linarith
    constructor <;> linarith
  · have := (stp v0 hM (u := p + d / 2) (by rw [e]; linarith)).1
    linarith
  · have := (stp v0 hM (u := -(p + d / 2)) (by rw [e]; linarith)).1
    rw [neg_sq, neg_div] at this
    linarith

/-- products of numbers in [0,1] -/
theorem prod_01 {ι : Type} (T : Finset ι) (x : ι → ℝ) (h : ∀ i ∈ T, 0 ≤ x i ∧ x i ≤ 1) :
    (0 ≤ ∏ i ∈ T, x i ∧ ∏ i ∈ T, x i ≤ 1) ∧ (∀ i ∈ T, ∏ i ∈ T, x i ≤ x i) ∧ ∀ θ : ℝ, 0 ≤ θ → (∀ i ∈ T, 1 - θ ≤ x i) → 1 - T.card * θ ≤ ∏ i ∈ T, x i := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    obtain ⟨⟨i1, i2⟩, i3, i4⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨a1, a2⟩ := h a (Finset.mem_insert_self a T)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine ⟨⟨mul_nonneg a1 i1, by nlinarith⟩, fun i hi => ?_, fun θ t0 ht => ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · nlinarith
      · have := i3 i hi; nlinarith
    · have b1 := i4 θ t0 fun i hi => ht i (Finset.mem_insert_of_mem hi)
      have b2 := ht a (Finset.mem_insert_self a T)
      push_cast
      nlinarith

/-! ## 3. Two closed disjoint sets -/
set_option maxHeartbeats 1600000 in
/-- **SEPARATION BY AN EXPLICIT FUNCTION** -/
theorem sep [Fintype s] {A B : Set (s → ℝ)} (cA : IsClosed A) (sA : SAlg A) (cB : IsClosed B) (sB : SAlg B) (dj : ∀ y ∈ A, y ∉ B) {η : ℝ} (η0 : 0 < η) :
    ∃ F : Basic E H → ℝ, Expl E H F ∧ ∀ y, (0 ≤ F y ∧ F y ≤ 1) ∧ (y.1 ∈ A → 1 - η ≤ F y) ∧ (y.1 ∈ B → F y ≤ η) := by
  classical
  obtain ⟨m, P, rfl⟩ := finiteness s A cA sA
  -- the gap on B
  let Gs : Set (s ⊕ Unit → ℝ) := ⋂ i : Fin m, ⋃ p : P i, {x | (0 : ℝ) < aeval x (-(rename Sum.inl p.1) - X (.inr ()) : MvPolynomial (s ⊕ Unit) Ralg)}
  have mG : ∀ (y : s → ℝ) (e : ℝ), (Sum.elim y fun _ => e : s ⊕ Unit → ℝ) ∈ Gs ↔ ∀ i, ∃ p ∈ P i, (aeval y p : ℝ) + e < 0 := fun y e => by
    simp only [Gs, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists, exists_prop, map_sub, map_neg, aeval_X, aeval_rename, Sum.elim_inr]
    refine forall_congr' fun i => exists_congr fun p => and_congr_right fun _ => ?_
    show 0 < -(aeval y p : ℝ) - e ↔ _
    constructor <;> intro h <;> linarith
  obtain ⟨C, N, C0, N0, gap⟩ := smallFun s B cB sB Gs (SAlg.iInter fun i => SAlg.iUnion fun p => sAlg_pos _) (by
    intro y0 hy0
    have h1 : ∀ i, ∃ p ∈ P i, (aeval y0 p : ℝ) < 0 := fun i => by
      by_contra c
      push Not at c
      exact dj y0 ⟨i, c⟩ hy0
    choose p hp h1 using h1
    have h2 : ∀ᶠ z : (s → ℝ) × ℝ in 𝓝 y0 ×ˢ 𝓝 0, ∀ i, (aeval z.1 (p i) : ℝ) + z.2 < 0 := by
      rw [← nhds_prod_eq]
      refine eventually_all.2 fun i => ?_
      have c : Continuous fun z : (s → ℝ) × ℝ => (aeval z.1 (p i) : ℝ) + z.2 := ((cont_val (p i)).comp continuous_fst).add continuous_snd
      exact c.continuousAt.eventually (gt_mem_nhds (by simpa using h1 i))
    obtain ⟨U, hU, V, hV, h3⟩ := eventually_prod_iff.1 h2
    obtain ⟨e0, e1, h4⟩ := Metric.eventually_nhds_iff.1 hV
    exact ⟨_, hU, e0, e1, fun y hy e he he' => (mG y e).2 fun i => ⟨p i, hp i, h3 hy.1 (h4 (by rw [Real.dist_eq, sub_zero, abs_of_pos he]; exact he')) i⟩⟩)
  let q : Basic E H → ℝ := fun y => C * (1 + ∑ i, y.1 i ^ 2) ^ N
  have q0 : ∀ y, 0 < q y := fun y => mul_pos (by exact_mod_cast C0) (pow_pos (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (y.1 i)]) N)
  let d : Basic E H → ℝ := fun y => (q y)⁻¹
  have d0 : ∀ y, 0 < d y := fun y => inv_pos.2 (q0 y)
  have eq : Expl E H q := by
    have e1 : Expl E H fun y => ∑ i, y.1 i ^ 2 := ex_sum Finset.univ (fun i y => y.1 i ^ 2) fun i _ => ex_pow (ex_co i) 2
    exact Expl.mul (ex_n C) (ex_pow (Expl.add ex_1 e1) N)
  have ed : Expl E H d := .inv eq fun y => (q0 y).ne'
  -- the number M
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = m + ∑ i, (P i).card := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ := exists_nat_gt ((S : ℝ) / η + 1)
  have M1 : (1 : ℝ) ≤ M := by
    have : (0 : ℝ) ≤ (S : ℝ) / η := div_nonneg (Nat.cast_nonneg _) η0.le
    linarith
  have M0 : (0 : ℝ) < M := by linarith
  have cnt : ∀ n : ℕ, n ≤ m + ∑ i, (P i).card → (n : ℝ) * (1 / M) ≤ η := fun n hn => by
    have h1 : (S : ℝ) / η < M := by linarith
    rw [div_lt_iff₀ η0] at h1
    have h2 : (n : ℝ) ≤ S := Nat.cast_le.2 (hS ▸ hn)
    rw [mul_one_div, div_le_iff₀ M0]; linarith
  have i0 : (0 : ℝ) ≤ 1 / M := (one_div_pos.2 M0).le
  let φ : MvPolynomial s Ralg → Basic E H → ℝ := fun p y => phi M (aeval y.1 p) (d y)
  have eφ : ∀ p, Expl E H (φ p) := fun p => by
    have eu : Expl E H fun y => (aeval y.1 p : ℝ) + d y * ((1 / 2 : ℚ) : ℝ) := .add (ex_poly p) (.mul ed (ex_q _))
    have ev : Expl E H fun y => d y * ((1 / (2 * M) : ℚ) : ℝ) := .mul ed (ex_q _)
    have pv : ∀ y, 0 < d y * ((1 / (2 * M) : ℚ) : ℝ) := fun y => mul_pos (d0 y) (by push_cast; positivity)
    have pr : ∀ y, 0 < ((aeval y.1 p : ℝ) + d y * ((1 / 2 : ℚ) : ℝ)) ^ 2 + (d y * ((1 / (2 * M) : ℚ) : ℝ)) ^ 2 := fun y => by have := pv y; positivity
    have e := Expl.mul (.add (ex_q 1) (.mul eu (.inv (.sqrt (.add (ex_pow eu 2) (ex_pow ev 2)) pr) fun y => (Real.sqrt_pos.2 (pr y)).ne'))) (ex_q (E := E) (H := H) (1 / 2))
    convert e using 2 with y
    simp only [φ, phi]
    push_cast
    rw [show d y * (1 / 2) = d y / 2 by ring, show d y * (1 / (2 * (M : ℝ))) = d y / (2 * M) by ring]
    ring
  let Ai : Fin m → Basic E H → ℝ := fun i y => ∏ p ∈ P i, φ p y
  have φb := fun (p : MvPolynomial s Ralg) (y : Basic E H) => phi_bd (p := (aeval y.1 p : ℝ)) M1 (d0 y)
  have Ab := fun (i : Fin m) (y : Basic E H) => prod_01 (P i) (fun p => φ p y) fun p _ => (φb p y).1
  have Fb := fun (y : Basic E H) => prod_01 Finset.univ (fun i => 1 - Ai i y) fun i _ => ⟨by linarith [(Ab i y).1.2], by linarith [(Ab i y).1.1]⟩
  refine ⟨fun y => 1 - ∏ i, (1 - Ai i y), ?_, fun y => ⟨⟨by linarith [(Fb y).1.2], by linarith [(Fb y).1.1]⟩, ?_, fun hy => ?_⟩⟩
  · have e1 : ∀ i, Expl E H fun y => 1 - Ai i y := fun i => by
      have := Expl.add (ex_q 1) (.mul (ex_q (E := E) (H := H) (-1)) (ex_prod (P i) φ fun p _ => eφ p))
      convert this using 2; push_cast; ring
    have := Expl.add (ex_q 1) (.mul (ex_q (E := E) (H := H) (-1)) (ex_prod Finset.univ (fun i y => 1 - Ai i y) fun i _ => e1 i))
    convert this using 2; push_cast; ring
  · rintro ⟨i, hi⟩
    have a1 := (Ab i y).2.2 (1 / M) i0 fun p hp => (φb p y).2.1 (hi p hp)
    have a2 := (Fb y).2.1 i (Finset.mem_univ i)
    have a3 := cnt (P i).card ((Finset.single_le_sum (f := fun i => (P i).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _))
    have a4 : 1 - ((P i).card : ℝ) * (1 / M) ≤ Ai i y := a1
    linarith
  · have h1 := (mG y.1 (d y)).1 (gap y.1 hy (d y) (d0 y) (by rw [one_div]))
    have a1 := (Fb y).2.2 (1 / M) i0 fun i _ => by
      obtain ⟨p, hp, h⟩ := h1 i
      have b1 := (φb p y).2.2 h
      have b2 : Ai i y ≤ φ p y := (Ab i y).2.1 p hp
      have b3 : φ p y ≤ 1 / M := b1
      linarith
    have a3 := cnt m (Nat.le_add_right _ _)
    rw [Finset.card_univ, Fintype.card_fin] at a1
    linarith

/-! ## 4. The theorem -/
/-- the average of N steps -/
theorem avg {N : ℕ} (hN : 0 < N) {x θ : ℝ} (hx : |x| ≤ 1) (t0 : 0 ≤ θ) (F : ℕ → ℝ) (h0 : ∀ k < N, 0 ≤ F k ∧ F k ≤ 1) (h1 : ∀ k < N, -1 + 2 * ((k : ℝ) + 1) / N ≤ x → 1 - θ ≤ F k) (h2 : ∀ k < N, x ≤ -1 + 2 * (k : ℝ) / N → F k ≤ θ) :
    |-1 + 2 / N * ∑ k ∈ Finset.range N, F k - x| ≤ 2 / N + 2 * θ := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (x + 1) * N / 2 := ⟨_, rfl⟩
  have ex : x = -1 + 2 * t / N := by rw [ht]; field_simp; ring
  -- each term is between two values that telescope
  have up : ∀ n ≤ N, ∑ k ∈ Finset.range n, F k ≤ t + 1 + n * θ := by
    intro n
    induction n with
    | zero => intro _; simp; rw [ht]; have := mul_nonneg (by linarith : 0 ≤ x + 1) n0.le; linarith
    | succ n ih =>
      intro hn
      by_cases c : x ≤ -1 + 2 * (n : ℝ) / N
      · rw [Finset.sum_range_succ]; push_cast
        linarith [ih (by omega), h2 n (by omega) c]
      · have h3 : (n : ℝ) < t := by
          rw [ex] at c; push Not at c
          have : 2 * (n : ℝ) / N < 2 * t / N := by linarith
          rw [div_lt_div_iff_of_pos_right n0] at this; linarith
        have h4 : ∑ k ∈ Finset.range (n + 1), F k ≤ (n + 1 : ℕ) := by
          refine (Finset.sum_le_sum fun k hk => (h0 k (by have := Finset.mem_range.1 hk; omega)).2).trans ?_
          simp
        push_cast at h4 ⊢
        have : 0 ≤ ((n : ℝ) + 1) * θ := by positivity
        linarith
  have lo : ∀ n ≤ N, min t n - 1 - n * θ ≤ ∑ k ∈ Finset.range n, F k := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ]; push_cast
      have i1 := ih (by omega)
      have i2 := (h0 n (by omega)).1
      by_cases c : -1 + 2 * ((n : ℝ) + 1) / N ≤ x
      · have h3 := h1 n (by omega) c
        have : min t ((n : ℝ) + 1) ≤ min t n + 1 := by
          rcases le_total t n with q | q
          · rw [min_eq_left q]; exact (min_le_left _ _).trans (by linarith)
          · rw [min_eq_right q]; exact min_le_right _ _
        linarith
      · have h3 : t < (n : ℝ) + 1 := by
          rw [ex] at c; push Not at c
          have : 2 * t / N < 2 * ((n : ℝ) + 1) / N := by linarith
          rw [div_lt_div_iff_of_pos_right n0] at this; linarith
        -- all k < n have F k >= 1 - θ
        have h4 : (n : ℝ) * (1 - θ) ≤ ∑ k ∈ Finset.range n, F k ∨ t < n := by
          by_cases q : t < n
          · exact .inr q
          · left
            push Not at q
            have : ∀ k ∈ Finset.range n, 1 - θ ≤ F k := fun k hk => by
              have hk := Finset.mem_range.1 hk
              refine h1 k (by omega) ?_
              have : (k : ℝ) + 1 ≤ t := le_trans (by exact_mod_cast hk) q
              rw [ex]
              have : 2 * ((k : ℝ) + 1) / N ≤ 2 * t / N := by rw [div_le_div_iff_of_pos_right n0]; linarith
              linarith
            simpa using Finset.card_nsmul_le_sum _ _ _ this
        rcases h4 with h4 | h4
        · have := min_le_left t ((n : ℝ) + 1)
          linarith
        · rw [min_eq_left h4.le] at i1
          rw [min_eq_left h3.le]
          linarith
  have a1 := up N le_rfl
  have a2 := lo N le_rfl
  have tN : t ≤ N := by rw [ht, div_le_iff₀ two_pos]; nlinarith
  rw [min_eq_left tN] at a2
  have e : -1 + 2 / N * ∑ k ∈ Finset.range N, F k - x = 2 / N * (∑ k ∈ Finset.range N, F k - t) := by rw [ex]; ring
  have e2 : 2 / N + 2 * θ = 2 / N * (1 + N * θ) := by field_simp
  rw [e, e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / N)]
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)

end

/-- **LEMMA 7, with no published theorem as hypothesis** -/
theorem approx : Approx := by
  classical
  intro s _ E H cS f hf fb sf η η0
  -- the level sets
  let up : ℚ → Set (s → ℝ) := fun c => Subtype.val '' {y : Basic E H | (c : ℝ) ≤ f y}
  let dn : ℚ → Set (s → ℝ) := fun c => Subtype.val '' {y : Basic E H | f y ≤ (c : ℝ)}
  have cu : ∀ c, IsClosed (up c) := fun c => cS.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_le continuous_const hf)
  have cd : ∀ c, IsClosed (dn c) := fun c => cS.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_le hf continuous_const)
  have mg : ∀ (y : s → ℝ) (z : Unit → ℝ), (Sum.elim y z : s ⊕ Unit → ℝ) ∈ Grf f ↔ ∃ h : y ∈ Basic E H, z () = f ⟨y, h⟩ := fun y z => by
    constructor
    · rintro ⟨y', e⟩
      have e1 : y = y'.1 := funext fun i => congrFun e (.inl i)
      subst e1
      exact ⟨y'.2, congrFun e (.inr ())⟩
    · rintro ⟨h, e⟩
      exact ⟨⟨y, h⟩, funext fun i => by
        rcases i with i | i
        · rfl
        · exact e⟩
  have su : ∀ c, SAlg (up c) := fun c => by
    have := SAlg.ex (SAlg.inter sf (sAlg_nn (X (.inr ()) - C (algebraMap ℚ Ralg c) : MvPolynomial (s ⊕ Unit) Ralg)))
    convert this using 1
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mg, map_sub, aeval_X, aeval_C, Sum.elim_inr, sub_nonneg]
    have ec : (algebraMap Ralg ℝ (algebraMap ℚ Ralg c) : ℝ) = c := (IsScalarTower.algebraMap_apply ℚ Ralg ℝ c).symm
    constructor
    · rintro ⟨y', h, rfl⟩
      exact ⟨fun _ => f y', ⟨y'.2, rfl⟩, by rw [ec]; exact h⟩
    · rintro ⟨z, ⟨h, e⟩, h2⟩
      exact ⟨⟨y, h⟩, by rw [ec, e] at h2; exact h2, rfl⟩
  have sd : ∀ c, SAlg (dn c) := fun c => by
    have := SAlg.ex (SAlg.inter sf (sAlg_nn (C (algebraMap ℚ Ralg c) - X (.inr ()) : MvPolynomial (s ⊕ Unit) Ralg)))
    convert this using 1
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mg, map_sub, aeval_X, aeval_C, Sum.elim_inr, sub_nonneg]
    have ec : (algebraMap Ralg ℝ (algebraMap ℚ Ralg c) : ℝ) = c := (IsScalarTower.algebraMap_apply ℚ Ralg ℝ c).symm
    constructor
    · rintro ⟨y', h, rfl⟩
      exact ⟨fun _ => f y', ⟨y'.2, rfl⟩, by rw [ec]; exact h⟩
    · rintro ⟨z, ⟨h, e⟩, h2⟩
      exact ⟨⟨y, h⟩, by rw [ec, e] at h2; exact h2, rfl⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (8 / η)
  have n0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have n1 : 0 < N := by exact_mod_cast n0
  let c : ℕ → ℚ := fun k => -1 + 2 * k / N
  have cl : ∀ k, (c k : ℝ) < c (k + 1) := fun k => by
    simp only [c]; push_cast
    have : (0 : ℝ) < 2 / N := by positivity
    have e : 2 * ((k : ℝ) + 1) / N = 2 * k / N + 2 / N := by ring
    linarith
  have st := fun k => sep (E := E) (H := H) (cu (c (k + 1))) (su _) (cd (c k)) (sd _) (by
    rintro _ ⟨y, h, rfl⟩ ⟨y', h', e⟩
    obtain rfl := Subtype.ext e
    have h : (c (k + 1) : ℝ) ≤ f y' := h
    have h' : f y' ≤ (c k : ℝ) := h'
    linarith [cl k]) (by positivity : 0 < η / 8)
  choose F eF hF using st
  refine ⟨fun y => -1 + 2 / N * ∑ k ∈ Finset.range N, F k y, ?_, fun y => ?_⟩
  · have := Expl.add (ex_q (-1)) (.mul (ex_q (E := E) (H := H) (2 / N)) (ex_sum (Finset.range N) F fun k _ => eF k))
    convert this using 2; push_cast; ring
  · have := avg n1 (fb y) (by positivity : 0 ≤ η / 8) (fun k => F k y) (fun k _ => (hF k y).1)
      (fun k _ h => (hF k y).2.1 ⟨y, by show (c (k + 1) : ℝ) ≤ f y; simp only [c]; push_cast; exact h, rfl⟩)
      (fun k _ h => (hF k y).2.2 ⟨y, by show f y ≤ (c k : ℝ); simp only [c]; push_cast; exact h, rfl⟩)
    refine this.trans_lt ?_
    have : 2 / (N : ℝ) < η / 4 := by
      rw [div_lt_iff₀ η0] at hN
      rw [div_lt_iff₀ n0]; linarith
    linarith

end PT4.Jx
