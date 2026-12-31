/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJointAll.Semialgebraic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE FINITENESS THEOREM IS PROVED, with no cited theorem: a closed semialgebraic set over the real algebraic numbers is a finite union of sets { p_1 >= 0, .., p_n >= 0 }.

Let S be closed and let { f = 0, q > 0 for q in Q } be a cell of the complement; f is a sum of squares, so f >= 0. S' = { (y,t) : y in S, t^2 q(y) >= 1 for all q in Q } is closed and f > 0 on S'. By `smallFun` for S' and { (y,t,e) : e < f(y) } there are C, N with f C (1 + |y|^2 + t^2)^N > 1 on S'. For y in S with all q(y) > 0 take t^2 = prod (1 + q)/g, g = prod q. Multiply by g^N: W(y) := g^N - f C ((1 + |y|^2) g + prod (1 + q))^N < 0. On the cell f = 0, so W = g^N > 0. So the open set { q > 0 for q in Q, W > 0 } has the cell in it and misses S (`cellU`). The complement of S is a finite union of cells, so S is the intersection of finitely many finite unions of sets { -p >= 0 }; distribute.

=== STATEMENTS
* finiteness : THE FINITENESS THEOREM IS PROVED, with no cited theorem: a closed semialgebraic set over the real algebraic numbers is a finite union of sets { p_1 >= 0, .., p_n >= 0 }.
* prod_ge : a product of numbers >= 1 is >= 1 and >= each factor
* cellU : **one cell**: a polynomial that is > 0 on the cell, and <= 0 on S where all q > 0
-/

/-! # Two polygons joint all: closed sets

An extract: this file holds only a part of the declarations of a larger file. -/

open MvPolynomial Filter Topology

namespace PT4.Jx

open PT4.Jc PT4.Sa PT4.Jl

section

variable {k : Type}

/-- a product of numbers >= 1 is >= 1 and >= each factor -/
theorem prod_ge {ι : Type} (s : Finset ι) (h : ι → ℝ) (h1 : ∀ i ∈ s, 1 ≤ h i) : 1 ≤ ∏ i ∈ s, h i ∧ ∀ i ∈ s, h i ≤ ∏ i ∈ s, h i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨i1, i2⟩ := ih fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have a1 := h1 a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha]
    refine ⟨by nlinarith, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · nlinarith
    · have := i2 i hi; nlinarith

theorem cont_val (p : MvPolynomial k Ralg) : Continuous fun y : k → ℝ => (aeval y p : ℝ) := by
  have : (fun y : k → ℝ => (aeval y p : ℝ)) = fun y => MvPolynomial.eval y (map (algebraMap Ralg ℝ) p) := by
    funext y; rw [eval_map, aeval_def]
  rw [this]; exact MvPolynomial.continuous_eval _

set_option maxHeartbeats 1600000 in
/-- **one cell**: a polynomial that is > 0 on the cell, and <= 0 on S where all q > 0 -/
theorem cellU [Fintype k] {S : Set (k → ℝ)} (hS : IsClosed S) (sS : SAlg S) (P Q : Finset (MvPolynomial k Ralg))
    (h : ∀ y ∈ S, ¬ ((∀ p ∈ P, aeval y p = (0 : ℝ)) ∧ ∀ q ∈ Q, (0 : ℝ) < aeval y q)) :
    ∃ W : MvPolynomial k Ralg, (∀ y : k → ℝ, (∀ p ∈ P, aeval y p = (0 : ℝ)) → (∀ q ∈ Q, (0 : ℝ) < aeval y q) → (0 : ℝ) < aeval y W) ∧ ∀ y ∈ S, (∀ q ∈ Q, (0 : ℝ) < aeval y q) → aeval y W ≤ (0 : ℝ) := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : MvPolynomial k Ralg, f = ∑ p ∈ P, p ^ 2 := ⟨_, rfl⟩
  have fv : ∀ y : k → ℝ, (aeval y f : ℝ) = ∑ p ∈ P, (aeval y p : ℝ) ^ 2 := fun y => by rw [hf, map_sum]; simp only [map_pow]
  have f0 : ∀ y : k → ℝ, (0 : ℝ) ≤ aeval y f := fun y => by rw [fv]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have fz : ∀ y : k → ℝ, (aeval y f : ℝ) = 0 ↔ ∀ p ∈ P, (aeval y p : ℝ) = 0 := fun y => by
    rw [fv, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
    exact forall₂_congr fun p _ => by simp
  have fp : ∀ y ∈ S, (∀ q ∈ Q, (0 : ℝ) < aeval y q) → (0 : ℝ) < aeval y f := fun y hy hq =>
    lt_of_le_of_ne (f0 y) fun e => h y hy ⟨(fz y).1 e.symm, hq⟩
  -- the closed set S'
  let S' : Set (k ⊕ Unit → ℝ) := {z | (fun i => z (.inl i)) ∈ S} ∩ ⋂ q : Q, {z | (0 : ℝ) ≤ aeval z (X (.inr ()) ^ 2 * rename Sum.inl q.1 - 1 : MvPolynomial (k ⊕ Unit) Ralg)}
  have mS' : ∀ z, z ∈ S' ↔ (fun i => z (.inl i)) ∈ S ∧ ∀ q ∈ Q, (1 : ℝ) ≤ z (.inr ()) ^ 2 * aeval (fun i => z (.inl i)) q := fun z => by
    simp only [S', Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall, map_sub, map_mul, map_pow, aeval_X, aeval_rename, map_one, sub_nonneg]
    rfl
  have cS' : IsClosed S' := by
    refine (hS.preimage (by fun_prop : Continuous fun (z : k ⊕ Unit → ℝ) i => z (.inl i))).inter (isClosed_iInter fun q => ?_)
    exact isClosed_le continuous_const (cont_val _)
  have sS' : SAlg S' := SAlg.inter (SAlg.pre sS Sum.inl) (SAlg.iInter fun q => sAlg_nn _)
  obtain ⟨C, N, C0, N0, hCN⟩ := smallFun (k ⊕ Unit) S' cS' sS' {x | (0 : ℝ) < aeval x (rename (fun i => .inl (.inl i)) f - X (.inr ()) : MvPolynomial ((k ⊕ Unit) ⊕ Unit) Ralg)} (sAlg_pos _) (by
    intro z0 hz0
    have hz := (mS' z0).1 hz0
    have p0 : (0 : ℝ) < aeval (fun i => z0 (.inl i)) f := fp _ hz.1 fun q hq => by
      have := hz.2 q hq
      by_contra c
      nlinarith [sq_nonneg (z0 (.inr ())), not_lt.1 c]
    have c : Continuous fun z : k ⊕ Unit → ℝ => (aeval (fun i => z (.inl i)) f : ℝ) := (cont_val f).comp (by fun_prop)
    refine ⟨_, c.continuousAt.eventually (lt_mem_nhds (half_lt_self p0)), (aeval (fun i => z0 (.inl i)) f : ℝ) / 2, half_pos p0, fun z hz e _ he => ?_⟩
    have h1 : (aeval (fun i => z0 (.inl i)) f : ℝ) / 2 < aeval (fun i => z (.inl i)) f := hz.1
    simp only [Set.mem_ofPred_eq, map_sub, aeval_X, aeval_rename, Sum.elim_inr, sub_pos]
    exact he.trans h1)
  have key : ∀ z ∈ S', 1 < (aeval (fun i => z (.inl i)) f : ℝ) * (C * (1 + (∑ i, z (.inl i) ^ 2 + z (.inr ()) ^ 2)) ^ N) := fun z hz => by
    have s0 : 0 ≤ ∑ i, z (.inl i) ^ 2 + z (.inr ()) ^ 2 := add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    have c0 : (0 : ℝ) < C := by exact_mod_cast C0
    have p0 : (0 : ℝ) < C * (1 + (∑ i, z (.inl i) ^ 2 + z (.inr ()) ^ 2)) ^ N := mul_pos c0 (pow_pos (by linarith) N)
    have := hCN z hz _ (by positivity) le_rfl
    simp only [Set.mem_ofPred_eq, map_sub, aeval_X, aeval_rename, Sum.elim_inr, sub_pos, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton] at this
    rw [div_lt_iff₀ p0] at this
    exact this
  refine ⟨(∏ q ∈ Q, q) ^ N - f * ((C : MvPolynomial k Ralg) * ((1 + ∑ i, X i ^ 2) * ∏ q ∈ Q, q + ∏ q ∈ Q, (1 + q)) ^ N), fun y hP hQ => ?_, fun y hy hQ => ?_⟩
  · simp only [map_sub, map_mul, map_pow, map_prod]
    rw [(fz y).2 hP, zero_mul, sub_zero]
    exact pow_pos (Finset.prod_pos hQ) N
  · obtain ⟨g, hg⟩ : ∃ g : ℝ, g = ∏ q ∈ Q, aeval y q := ⟨_, rfl⟩
    obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∏ q ∈ Q, (1 + (aeval y q : ℝ)) / aeval y q := ⟨_, rfl⟩
    have g0 : 0 < g := by rw [hg]; exact Finset.prod_pos hQ
    have fac : ∀ q ∈ Q, 1 ≤ (1 + (aeval y q : ℝ)) / aeval y q := fun q hq => by rw [le_div_iff₀ (hQ q hq)]; linarith [hQ q hq]
    obtain ⟨T1, T2⟩ := prod_ge Q _ fac
    rw [← hT] at T1 T2
    have Tg : T * g = ∏ q ∈ Q, (1 + (aeval y q : ℝ)) := by rw [hT, hg, Finset.prod_div_distrib, div_mul_cancel₀ _ (by rw [← hg]; exact g0.ne')]
    have hz : (Sum.elim y fun _ => √T : k ⊕ Unit → ℝ) ∈ S' := (mS' _).2 ⟨hy, fun q hq => by
      show (1 : ℝ) ≤ √T ^ 2 * aeval y q
      rw [Real.sq_sqrt (by linarith)]
      have := mul_le_mul_of_nonneg_right (T2 q hq) (hQ q hq).le
      rw [div_mul_cancel₀ _ (hQ q hq).ne'] at this
      linarith [hQ q hq]⟩
    have k1 := key _ hz
    change 1 < (aeval y f : ℝ) * (C * (1 + (∑ i, y i ^ 2 + √T ^ 2)) ^ N) at k1
    rw [Real.sq_sqrt (by linarith)] at k1
    simp only [map_sub, map_mul, map_pow, map_prod, map_add, map_one, map_sum, aeval_X, map_natCast]
    rw [← hg, ← Tg, show (1 + ∑ i, y i ^ 2) * g + T * g = (1 + (∑ i, y i ^ 2 + T)) * g by ring, mul_pow]
    have := mul_lt_mul_of_pos_right k1 (pow_pos g0 N)
    linarith

end

/-- **THE FINITENESS THEOREM** -/
theorem finiteness : Finiteness := by
  classical
  intro k _ S hS sS
  obtain ⟨m, P, Q, e⟩ := SAlg.compl sS
  have me : ∀ y, y ∉ S ↔ ∃ i, (∀ p ∈ P i, aeval y p = (0 : ℝ)) ∧ ∀ p ∈ Q i, (0 : ℝ) < aeval y p := fun y => by
    have := Set.ext_iff.1 e y; exact this
  choose W h1 h2 using fun i => cellU hS sS (P i) (Q i) fun y hy h => (me y).2 ⟨i, h⟩ hy
  let R : Fin m → Finset (MvPolynomial k Ralg) := fun i => insert (W i) (Q i)
  have mS : ∀ y, y ∈ S ↔ ∀ i, ∃ p ∈ R i, (0 : ℝ) ≤ aeval y (-p) := fun y => by
    constructor
    · intro hy i
      by_cases q : ∀ q ∈ Q i, (0 : ℝ) < aeval y q
      · exact ⟨W i, Finset.mem_insert_self _ _, by rw [map_neg]; linarith [h2 i y hy q]⟩
      · push Not at q
        obtain ⟨q, hq, h⟩ := q
        exact ⟨q, Finset.mem_insert_of_mem hq, by rw [map_neg]; linarith⟩
    · intro h
      by_contra hy
      obtain ⟨i, a, b⟩ := (me y).1 hy
      obtain ⟨p, hp, h⟩ := h i
      rw [map_neg] at h
      rcases Finset.mem_insert.1 hp with rfl | hp
      · linarith [h1 i y a b]
      · linarith [b p hp]
  let σ := Fintype.equivFin (∀ i, {p // p ∈ R i})
  refine ⟨_, fun j => Finset.univ.image fun i => -((σ.symm j) i).1, ?_⟩
  ext y
  rw [mS]
  constructor
  · intro h
    choose p hp h using h
    refine ⟨σ fun i => ⟨p i, hp i⟩, fun q hq => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
    simpa using h i
  · rintro ⟨j, h⟩ i
    exact ⟨_, ((σ.symm j) i).2, h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩

end PT4.Jx
