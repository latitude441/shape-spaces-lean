/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJointAll.JumpCount

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Continuous definable step functions, their number does not depend on y.
(1) By `few` there is K such that in each chain of K + 1 intervals one jump is at most eps: a jump greater than eps passes strictly over a number of a finite rational grid, for some e.
(2) W(y, u) = the maximum of the sums of (J - eps)^+ over the chains of K + 1 intervals in [0, u]; V(y, u) = u + W(y, u). V is continuous and definable, V(y, 0) = 0, V(y, u') - V(y, u) >= (u' - u) + (J(y; u, u') - eps)^+, 1 <= V(y, 1) <= B.
(3) u_i(y) is the only u in [0,1] with V(y, u) = (i/m) V(y, 1). u_i(y) < a holds if and only if (i/m) V(y, 1) < V(y, a); so u_i is continuous. For m eps >= B the step of V is at most eps, so J <= 2 eps.

Notes on the statements. No cited theorem.

=== STATEMENTS
* osc_steps : Continuous definable step functions, their number does not depend on y.
* chn_dn : The chains are a definable set
* max_dn : The sentence "w is the maximum over the chains" is definable
-/

/-! # Two polygons joint all: step number

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Filter Topology PT4.Sa

set_option linter.unusedSectionVars false

namespace PT4.Jc

variable {s : Type} {ι : Type} [Fintype ι]

/-- the family as functions of y and t -/
def cu (G : ι → (s ⊕ Unit → ℝ) → ℝ) (S : Set (s → ℝ)) : ι → S → ℝ → ℝ := fun e y t => G e (Sum.elim y.1 fun _ => t)

variable {G : ι → (s ⊕ Unit → ℝ) → ℝ} {S : Set (s → ℝ)}

/-- (1) -/
theorem chain_few (Gd : ∀ e, DF (G e)) (Gb : ∀ e z, |G e z| ≤ 1) {ε : ℝ} (e0 : 0 < ε) : ∃ K : ℕ, ∀ (y : S), ∀ p ∈ Chn (K + 1), ∃ i, Jm (cu G S) y (p (.inl i)) (p (.inr i)) ≤ ε := by
  classical
  set δ : ℝ := ε / (Fintype.card ι + 1) with hδ
  have δ0 : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt δ0
  have N0 : (0 : ℝ) < N + 1 := by positivity
  let P : ι × Set.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ) → (s ⊕ Unit → ℝ) → Prop := fun q z => (((q.2.1 : ℚ) / (N + 1 : ℚ) : ℚ) : ℝ) < G q.1 z
  obtain ⟨K, hK⟩ := few (P := P) fun q => Dn.lt (DF.rat _) (Gd q.1)
  refine ⟨K, fun y p hp => ?_⟩
  by_contra k; push Not at k
  have lt : ∀ i, p (.inl i) < p (.inr i) := fun i => lt_of_le_of_ne (hp.2.1 i) fun q => by
    have := k i; rw [q] at this; simp [Jm] at this; linarith
  refine absurd (hK y.1 (K + 1) (fun i => p (.inl i)) (fun i => p (.inr i)) lt hp.2.2 fun i => ?_) (by omega)
  obtain ⟨e, he⟩ : ∃ e, δ < |cu G S e y (p (.inr i)) - cu G S e y (p (.inl i))| := by
    by_contra q; push Not at q
    have h1 : Jm (cu G S) y (p (.inl i)) (p (.inr i)) ≤ Fintype.card ι * δ := by
      unfold Jm
      calc _ ≤ ∑ _e : ι, δ := Finset.sum_le_sum fun e _ => q e
        _ = _ := by simp
    have h2 : (Fintype.card ι + 1 : ℝ) * δ = ε := by rw [hδ]; field_simp
    have := k i; linarith
  have grid : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → δ < b - a → ∃ j : Set.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ), a < (((j.1 : ℚ) / (N + 1 : ℚ) : ℚ) : ℝ) ∧ (((j.1 : ℚ) / (N + 1 : ℚ) : ℚ) : ℝ) < b := fun a b ha hb hab => by
    have ha := abs_le.1 ha; have hb := abs_le.1 hb
    let j : ℤ := ⌊a * (N + 1)⌋ + 1
    have j1 : a * (N + 1) < j := by simp only [j]; push_cast; exact Int.lt_floor_add_one _
    have j2 : (j : ℝ) ≤ a * (N + 1) + 1 := by simp only [j]; push_cast; linarith [Int.floor_le (a * (N + 1 : ℝ))]
    have j3 : (j : ℝ) < b * (N + 1) := by
      have : 1 < δ * (N + 1) := by rwa [div_lt_iff₀ N0] at hN
      nlinarith
    refine ⟨⟨j, ?_, ?_⟩, ?_, ?_⟩
    · have : ((-(N + 1 : ℤ) : ℤ) : ℝ) < j := by push_cast; nlinarith [ha.1]
      have : -(N + 1 : ℤ) < j := by exact_mod_cast this
      exact this.le
    · have : (j : ℝ) < ((N + 1 : ℤ) : ℝ) := by push_cast; nlinarith [hb.2]
      exact (by exact_mod_cast this : j < (N + 1 : ℤ)).le
    · push_cast; rwa [lt_div_iff₀ N0]
    · push_cast; rwa [div_lt_iff₀ N0]
  rcases lt_abs.1 he with he | he
  · obtain ⟨j, j1, j2⟩ := grid _ _ (Gb e _) (Gb e _) he
    exact ⟨(e, j), fun q => absurd (q.2 j2) j1.not_gt⟩
  · obtain ⟨j, j1, j2⟩ := grid _ _ (Gb e _) (Gb e _) (by rwa [neg_sub] at he)
    exact ⟨(e, j), fun q => absurd (q.1 j2) j1.not_gt⟩

/-- the chains are a definable set -/
theorem chn_dn {k : Type} {n : ℕ} {f : Fin n ⊕ Fin n → (k → ℝ) → ℝ} (hf : ∀ i, DF (f i)) : Dn fun z => (fun i => f i z) ∈ Chn n := by
  have z0 : DF fun _ : k → ℝ => ((0 : ℚ) : ℝ) := DF.rat 0
  have z1 : DF fun _ : k → ℝ => ((1 : ℚ) : ℝ) := DF.rat 1
  refine ((Dn.fin fun i => (Dn.le z0 (hf i)).and (Dn.le (hf i) z1)).and ((Dn.fin fun i : Fin n => Dn.le (hf (.inl i)) (hf (.inr i))).and (Dn.fin fun i : Fin n => Dn.fin fun j : Fin n => (Dn.triv (i < j)).imp (Dn.le (hf (.inr i)) (hf (.inl j)))))).congr fun z => ?_
  simp only [Chn, Set.mem_ofPred_eq, Rat.cast_zero, Rat.cast_one]

/-- the family on all of the coordinate space -/
def cv (G : ι → (s ⊕ Unit → ℝ) → ℝ) : ι → (s → ℝ) → ℝ → ℝ := fun e y t => G e (Sum.elim y fun _ => t)

theorem ph_cv (ε : ℝ) (n : ℕ) (y : S) (u : ℝ) (p) : Ph (cu G S) ε n y u p = Ph (cv G) ε n y.1 u p := rfl

theorem ph_df {k : Type} (Gd : ∀ e, DF (G e)) (ε : ℚ) {n : ℕ} {Y : s → (k → ℝ) → ℝ} (hY : ∀ i, DF (Y i)) {U : (k → ℝ) → ℝ} (hU : DF U) {p : Fin n ⊕ Fin n → (k → ℝ) → ℝ} (hp : ∀ i, DF (p i)) [Finite s] :
    DF fun z => Ph (cv G) ε n (fun i => Y i z) (U z) fun i => p i z := by
  have g1 : ∀ e j, DF fun z => G e (Sum.elim (fun i => Y i z) fun _ => min (p j z) (U z)) := fun e j => by
    have := (Gd e).comp (f := Sum.elim Y fun _ z => min (p j z) (U z)) (by
      rintro (i | i)
      · exact hY i
      · exact (hp j).min hU)
    have e' : (fun z => G e (Sum.elim (fun i => Y i z) fun _ => min (p j z) (U z))) = fun z => G e fun i => (Sum.elim Y fun _ z => min (p j z) (U z) : s ⊕ Unit → (k → ℝ) → ℝ) i z := by
      funext z; congr 1; funext i; rcases i with i | i <;> rfl
    rw [e']; exact this
  have := DF.sum Finset.univ fun i : Fin n => ((DF.sum Finset.univ fun e : ι => ((g1 e (.inr i)).sub (g1 e (.inl i))).abs).sub (DF.rat ε)).max (DF.rat 0)
  simp only [Rat.cast_zero] at this
  exact this

/-- the sentence "w is the maximum over the chains" is definable -/
theorem max_dn [Finite s] (hS : Dn fun y => y ∈ S) (Gd : ∀ e, DF (G e)) (ε : ℚ) (n : ℕ) :
    Dn fun x : (s ⊕ Unit) ⊕ Unit → ℝ => ((fun i => x (.inl (.inl i))) ∈ S ∧ (∀ p : Fin n ⊕ Fin n → ℝ, p ∈ Chn n → Ph (cv G) ε n (fun i => x (.inl (.inl i))) (x (.inl (.inr ()))) p ≤ x (.inr ())) ∧ ∃ p : Fin n ⊕ Fin n → ℝ, p ∈ Chn n ∧ Ph (cv G) ε n (fun i => x (.inl (.inl i))) (x (.inl (.inr ()))) p = x (.inr ())) ∨ ((fun i => x (.inl (.inl i))) ∉ S ∧ x (.inr ()) = ((0 : ℚ) : ℝ)) := by
  have hQ := ph_df (k := ((s ⊕ Unit) ⊕ Unit) ⊕ (Fin n ⊕ Fin n)) (n := n) Gd ε (fun i => DF.crd (.inl (.inl (.inl i)))) (DF.crd (.inl (.inl (.inr ())))) fun i => DF.crd (.inr i)
  have hC := chn_dn (k := ((s ⊕ Unit) ⊕ Unit) ⊕ (Fin n ⊕ Fin n)) (n := n) fun i => DF.crd (.inr i)
  have hw := DF.crd (k := ((s ⊕ Unit) ⊕ Unit) ⊕ (Fin n ⊕ Fin n)) (.inl (.inr ()))
  have a := (hC.imp (Dn.le hQ hw)).all
  have b := (hC.and (Dn.eq hQ hw)).ex
  have m := hS.sub (j := (s ⊕ Unit) ⊕ Unit) fun i => .inl (.inl i)
  have t := (m.and (a.and b)).or (m.not.and (Dn.eq (DF.crd (.inr ())) (DF.rat 0)))
  simp only [Sum.elim_inl, Sum.elim_inr] at t
  exact t

theorem ww_df [Finite s] (hS : Dn fun y => y ∈ S) (Gd : ∀ e, DF (G e)) (Gc : ∀ e, Continuous fun p : S × ℝ => cu G S e p.1 p.2) (ε : ℚ) (n : ℕ) :
    ∃ W : (s ⊕ Unit → ℝ) → ℝ, DF W ∧ ∀ (y : S) u, W (Sum.elim y.1 fun _ => u) = Ww (cu G S) ε n y u := by
  classical
  let w0 : (s → ℝ) → ℝ → ℝ := fun y u => if h : y ∈ S then Ww (cu G S) ε n ⟨y, h⟩ u else 0
  have w1 : ∀ (y : s → ℝ) (h : y ∈ S) u, w0 y u = Ww (cu G S) ε n ⟨y, h⟩ u := fun y h u => dite_eq_left h
  have w2 : ∀ (y : s → ℝ) (h : y ∉ S) u, w0 y u = 0 := fun y h u => dite_eq_right h
  clear_value w0
  refine ⟨fun z => w0 (fun i => z (.inl i)) (z (.inr ())), ?_, fun y u => w1 y.1 y.2 u⟩
  refine DF.of (max_dn hS Gd ε n) fun z w => ?_
  have key : ∀ (y : s → ℝ) (u : ℝ), w = w0 y u ↔ (y ∈ S ∧ (∀ p : Fin n ⊕ Fin n → ℝ, p ∈ Chn n → Ph (cv G) ε n y u p ≤ w) ∧ ∃ p : Fin n ⊕ Fin n → ℝ, p ∈ Chn n ∧ Ph (cv G) ε n y u p = w) ∨ (y ∉ S ∧ w = ((0 : ℚ) : ℝ)) := fun y u => by
    by_cases h : y ∈ S
    · rw [w1 y h]
      obtain ⟨p, p1, p2, p3⟩ := Ww_max (ε := ε) Gc n ⟨y, h⟩ u
      simp only [ph_cv] at p2 p3
      rw [p2]
      constructor
      · rintro rfl; exact .inl ⟨h, p3, p, p1, rfl⟩
      · rintro (⟨-, h1, q, q1, q2⟩ | ⟨k, -⟩)
        · exact le_antisymm (by rw [← q2]; exact p3 q q1) (h1 p p1)
        · exact absurd h k
    · rw [w2 y h, Rat.cast_zero]
      exact ⟨fun q => .inr ⟨h, q⟩, fun q => q.elim (fun q => absurd q.1 h) fun q => q.2⟩
  exact key _ _

theorem osc_steps [Finite s] (hS : Dn fun y => y ∈ S) (Gd : ∀ e, DF (G e)) (Gb : ∀ e z, |G e z| ≤ 1) (Gc : ∀ e, Continuous fun p : S × ℝ => cu G S e p.1 p.2) {ε : ℚ} (e0 : 0 < ε) :
    ∃ (m : ℕ) (u : ℕ → S → ℝ), (∀ i, Continuous (u i)) ∧ (∀ i, ∃ u' : (s → ℝ) → ℝ, DF u' ∧ ∀ y : S, u' y.1 = u i y) ∧ (∀ i y, 0 ≤ u i y ∧ u i y ≤ 1) ∧ (∀ y, u 0 y = 0) ∧ (∀ y, u m y = 1) ∧
      ∀ i < m, ∀ y, Jm (cu G S) y (u i y) (u (i + 1) y) ≤ 2 * ε := by
  classical
  have e0' : (0 : ℝ) < ε := by exact_mod_cast e0
  obtain ⟨K, hK⟩ := chain_few (S := S) Gd Gb e0'
  set W := Ww (cu G S) (ε : ℝ) (K + 1) with hW
  let V : S → ℝ → ℝ := fun y u => u + W y u
  have Vc : Continuous fun q : S × ℝ => V q.1 q.2 := continuous_snd.add (Ww_cont Gc _)
  have Va : ∀ y {u u' : ℝ}, 0 ≤ u → u ≤ u' → u' ≤ 1 → V y u + (u' - u) + max (Jm (cu G S) y u u' - ε) 0 ≤ V y u' := fun y u u' h0 h1 h2 => by
    have := Ww_add (ε := (ε : ℝ)) Gc y (hK y) h0 h1 h2
    simp only [V]; linarith
  have Vm : ∀ y {u u' : ℝ}, 0 ≤ u → u < u' → u' ≤ 1 → V y u < V y u' := fun y u u' h0 h1 h2 => by
    have := Va y h0 h1.le h2; have := le_max_right (Jm (cu G S) y u u' - ε) 0; linarith
  have V0 : ∀ y, V y 0 = 0 := fun y => by
    obtain ⟨p, p1, p2, -⟩ := Ww_max (ε := (ε : ℝ)) Gc (K + 1) y 0
    simp only [V, hW]; rw [p2, zero_add]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [min_eq_right (p1.1 _).1, min_eq_right (p1.1 _).1]
    simp [Jm]; exact_mod_cast e0.le
  set B : ℝ := 1 + ((K + 1 : ℕ) : ℝ) * (2 * Fintype.card ι) with hB
  have B1 : 1 ≤ B := by rw [hB]; have : (0 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * (2 * Fintype.card ι) := by positivity
                        linarith
  have V1 : ∀ y, 1 ≤ V y 1 ∧ V y 1 ≤ B := fun y => by
    obtain ⟨p, p1, p2, -⟩ := Ww_max (ε := (ε : ℝ)) Gc (K + 1) y 1
    simp only [V, hW, hB]; rw [p2]
    exact ⟨by linarith [Ph_nn (g := cu G S) (ε := (ε : ℝ)) (K + 1) y 1 p], by linarith [Ph_le (g := cu G S) e0'.le (fun e y t => Gb e _) (K + 1) y 1 p]⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (B / ε)
  have m0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  let τ : ℕ → ℚ := fun i => min ((i : ℚ) / m) 1
  have τv : ∀ i, ((τ i : ℚ) : ℝ) = min ((i : ℝ) / m) 1 := fun i => by simp only [τ]; push_cast; rfl
  have τ0 : ∀ i, 0 ≤ ((τ i : ℚ) : ℝ) ∧ ((τ i : ℚ) : ℝ) ≤ 1 := fun i => by rw [τv]; exact ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have ex : ∀ i y, ∃ u ∈ Set.Icc (0 : ℝ) 1, V y u = τ i * V y 1 := fun i y => by
    have c : ContinuousOn (V y) (Set.Icc 0 1) := (Vc.comp (Continuous.prodMk continuous_const continuous_id)).continuousOn
    refine intermediate_value_Icc zero_le_one c ⟨?_, ?_⟩
    · rw [V0]; exact mul_nonneg (τ0 i).1 (zero_le_one.trans (V1 y).1)
    · exact mul_le_of_le_one_left (zero_le_one.trans (V1 y).1) (τ0 i).2
  choose u u01 hu using ex
  have uq : ∀ i y {w : ℝ}, 0 ≤ w → w ≤ 1 → V y w = τ i * V y 1 → w = u i y := fun i y w w0 w1 h => by
    rcases lt_trichotomy w (u i y) with k | k | k
    · have := Vm y w0 k (u01 i y).2; rw [h, hu] at this; exact absurd this (lt_irrefl _)
    · exact k
    · have := Vm y (u01 i y).1 k w1; rw [h, hu] at this; exact absurd this (lt_irrefl _)
  have Va' : ∀ a, Continuous fun y => V y a := fun a => Vc.comp (Continuous.prodMk continuous_id continuous_const)
  have uc : ∀ i, Continuous (u i) := fun i => by
    refine continuous_iff_continuousAt.2 fun y0 => tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · by_cases a0 : a < 0
      · exact Eventually.of_forall fun y => a0.trans_le (u01 i y).1
      · push Not at a0
        have h := Vm y0 a0 ha (u01 i y0).2
        rw [hu] at h
        filter_upwards [(isOpen_lt (Va' a) (continuous_const.mul (Va' 1))).mem_nhds h] with y hy
        by_contra k; push Not at k
        have hy : V y a < τ i * V y 1 := hy
        rcases k.eq_or_lt with k | k
        · rw [← hu, k] at hy; exact lt_irrefl _ hy
        · have := Vm y (u01 i y).1 k (ha.le.trans (u01 i y0).2); rw [hu] at this; linarith
    · by_cases a1 : 1 < a
      · exact Eventually.of_forall fun y => (u01 i y).2.trans_lt a1
      · push Not at a1
        have h := Vm y0 (u01 i y0).1 ha a1
        rw [hu] at h
        filter_upwards [(isOpen_lt (continuous_const.mul (Va' 1)) (Va' a)).mem_nhds h] with y hy
        by_contra k; push Not at k
        have hy : τ i * V y 1 < V y a := hy
        rcases k.eq_or_lt with k | k
        · rw [← hu, ← k] at hy; exact lt_irrefl _ hy
        · have := Vm y ((u01 i y0).1.trans ha.le) k (u01 i y).2; rw [hu] at this; linarith
  obtain ⟨W', hW', eW⟩ := ww_df hS Gd Gc ε (K + 1)
  have ud : ∀ i, ∃ u' : (s → ℝ) → ℝ, DF u' ∧ ∀ y : S, u' y.1 = u i y := fun i => by
    refine ⟨ext0 (u i), ?_, ext0_v _⟩
    have c1 : DF fun z : s ⊕ Unit → ℝ => W' z := hW'
    have c2 : DF fun z : s ⊕ Unit → ℝ => W' (Sum.elim (fun i => z (.inl i)) fun _ => ((1 : ℚ) : ℝ)) := by
      have := hW'.comp (f := Sum.elim (fun i (z : s ⊕ Unit → ℝ) => z (.inl i)) fun _ _ => ((1 : ℚ) : ℝ)) (by
        rintro (i | i); exacts [DF.crd _, DF.rat 1])
      have e' : (fun z : s ⊕ Unit → ℝ => W' (Sum.elim (fun i => z (.inl i)) fun _ => ((1 : ℚ) : ℝ))) = fun z => W' fun i => (Sum.elim (fun i (z : s ⊕ Unit → ℝ) => z (.inl i)) fun _ _ => ((1 : ℚ) : ℝ) : s ⊕ Unit → (s ⊕ Unit → ℝ) → ℝ) i z := by
        funext z; congr 1; funext i; rcases i with i | i <;> rfl
      rw [e']; exact this
    have w : DF fun z : s ⊕ Unit → ℝ => z (.inr ()) := DF.crd _
    have m : Dn fun x : s ⊕ Unit → ℝ => (fun i => x (.inl i)) ∈ S := hS.sub Sum.inl
    refine DF.of ((m.and ((Dn.le (DF.rat 0) w).and ((Dn.le w (DF.rat 1)).and (Dn.eq (w.add c1) ((DF.rat (τ i)).mul ((DF.rat 1).add c2)))))).or (m.not.and (Dn.eq w (DF.rat 0)))) fun y w => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, Rat.cast_zero, Rat.cast_one]
    by_cases h : y ∈ S
    · have e1 := eW ⟨y, h⟩ w; have e2 := eW ⟨y, h⟩ 1
      simp only at e1 e2
      have e3 : ext0 (u i) y = u i ⟨y, h⟩ := ext0_v (u i) ⟨y, h⟩
      rw [e1, e2, e3]
      simp only [h, not_true, true_and, false_and, or_false]
      exact ⟨by rintro rfl; exact ⟨(u01 i _).1, (u01 i _).2, hu i _⟩, fun ⟨h1, h2, h3⟩ => uq i _ h1 h2 h3⟩
    · have e3 : ext0 (u i) y = 0 := by unfold ext0; rw [dite_eq_right h]
      rw [e3]; simp only [h, not_false_eq_true, true_and, false_and, false_or]
  refine ⟨m, u, uc, ud, fun i y => u01 i y, fun y => ?_, fun y => ?_, fun i hi y => ?_⟩
  · refine (uq 0 y le_rfl zero_le_one ?_).symm
    rw [V0, τv]; simp
  · refine (uq m y zero_le_one le_rfl ?_).symm
    rw [τv, div_self m0.ne', min_self, one_mul]
  · have im : ((i + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hi
    have t1 : ((τ i : ℚ) : ℝ) = i / m := by rw [τv, min_eq_left]; rw [div_le_one m0]; push_cast at im; linarith
    have t2 : ((τ (i + 1) : ℚ) : ℝ) = (i + 1) / m := by rw [τv, min_eq_left]; · push_cast; rfl
                                                        · rw [div_le_one m0]; exact im
    have hd : V y (u (i + 1) y) - V y (u i y) = V y 1 / m := by rw [hu, hu, t1, t2]; ring
    have h1 : V y 1 / m ≤ ε := by
      rw [div_le_iff₀ m0]; rw [div_lt_iff₀ e0'] at hm; have := (V1 y).2; linarith
    have p0 : 0 < V y 1 / m := div_pos (lt_of_lt_of_le one_pos (V1 y).1) m0
    have le : u i y ≤ u (i + 1) y := by
      by_contra k; push Not at k
      have := Vm y (u01 (i + 1) y).1 k (u01 i y).2; linarith
    have := Va y (u01 i y).1 le (u01 (i + 1) y).2
    have := le_max_left (Jm (cu G S) y (u i y) (u (i + 1) y) - ε) 0
    linarith

end PT4.Jc
