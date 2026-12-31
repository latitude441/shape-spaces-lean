/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Prism
public import Library.FacetFamilyEveryType.Depth

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The truncated prism of a family with one regular small number, in every dimension.
Each step that says "for small eps" gets an explicit bound. (triangular system) if eps <= 1 and eps sum_j A_ij / A_jj <= 1/2 for all i, the solution has eps^i / (2 A_ii) <= l_i <= eps^i / A_ii. (corner) eps < al_sg(x_(b_j)) / (2 A_jj). (chain) eps < 1 / (2 C) with C = 1 + the sum of f(x_b) / (al_sg + al_tau)(x_b) over the vertices b that are not in both faces. The vertices b_j come from the flags alone, so they are the same for all y; all bounds are quotients of regular functions, and `fam_low` gives one regular lower bound of them all. The rest is the text of `Gm.real` at one eps.

Notes on the statements. S is any basic set; no compactness; one regular function in place of one rational number. No cited theorem.

=== STATEMENTS
* real_fam : The truncated prism over a regular family of polytopes of one type with ONE regular function eps > 0 on S: the forms with the numbers eps^i have the table `Rlz` of a truncated prism at each point of S (`real_fam`).
* triE : THE TRIANGULAR SYSTEM with explicit bounds
* realE : LEMMA 1 at ONE number eps with the properties of the corners and of the chains
* corner_fam : a corner of a flag and one face: a regular bound for eps
* chain_fam : Two faces: a regular bound for eps
-/

/-! # Facet family dim: prism

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Fdm

open PT4.Dm PT4.Dm.Prm PT4.Fp

open PT4Fin (Eh)

open PT4.Fa (fam_low Reg.one Reg.zero)

/-- THE TRIANGULAR SYSTEM with explicit bounds -/
theorem triE {E : Type} [AddCommGroup E] [Module ℝ E] {ε : ℝ} (e0 : 0 < ε) (e1 : ε ≤ 1) : ∀ (D : ℕ) (x : ℕ → E) (A : ℕ → Dual ℝ E), (∀ i j, j < i → i ≤ D → A i (x j) = 0) → (∀ i, i < D → 0 < A i (x i)) →
    (∀ i j, i ≤ D → j < D → 0 ≤ A i (x j)) → (∀ i, i < D → ε * ∑ j ∈ Finset.range D, A i (x j) / A j (x j) ≤ 1 / 2) →
    ∃ l : ℕ → ℝ, (∀ i, i < D → ε ^ i / (2 * A i (x i)) ≤ l i ∧ l i ≤ ε ^ i / A i (x i)) ∧ ∀ i, i ≤ D → A i (∑ j ∈ Finset.range D, l j • x j) = if i < D then ε ^ i else 0 := by
  intro D
  induction D with
  | zero => exact fun x A _ _ _ _ => ⟨0, fun i h => absurd h (Nat.not_lt_zero i), fun i h => by simp⟩
  | succ D ih =>
    intro x A h0 hp hn hs
    have tn : ∀ i j, i ≤ D + 1 → j < D + 1 → 0 ≤ A i (x j) / A j (x j) := fun i j a b => div_nonneg (hn i j a b) (hp j b).le
    obtain ⟨l, l1, l2⟩ := ih (fun j => x (j + 1)) (fun i => A (i + 1)) (fun i j a b => h0 _ _ (by omega) (by omega)) (fun i a => hp _ (by omega)) (fun i j a b => hn _ _ (by omega) (by omega)) fun i hi => by
      have := hs (i + 1) (by omega)
      rw [Finset.sum_range_succ'] at this
      refine le_trans (mul_le_mul_of_nonneg_left ?_ e0.le) this
      linarith [tn (i + 1) 0 (by omega) (by omega)]
    have p0 := hp 0 (Nat.succ_pos D)
    set a := A 0 (x 0) with ha
    set S := ∑ j ∈ Finset.range D, l j * A 0 (x (j + 1)) with hS
    have ln : ∀ j, j < D → 0 ≤ l j := fun j hj => (div_nonneg (by positivity) (by have := hp (j + 1) (by omega); linarith)).trans (l1 j hj).1
    have S0 : 0 ≤ S := Finset.sum_nonneg fun j hj => mul_nonneg (ln j (Finset.mem_range.1 hj)) (hn _ _ (Nat.zero_le _) (by have := Finset.mem_range.1 hj; omega))
    have S1 : S ≤ ∑ j ∈ Finset.range D, A 0 (x (j + 1)) / A (j + 1) (x (j + 1)) := Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      have q0 := hp (j + 1) (by omega)
      have q1 := hn 0 (j + 1) (Nat.zero_le _) (by omega)
      have q2 : l j ≤ 1 / A (j + 1) (x (j + 1)) := (l1 j hj).2.trans (div_le_div_of_nonneg_right (pow_le_one₀ e0.le e1) q0.le)
      calc _ ≤ 1 / A (j + 1) (x (j + 1)) * A 0 (x (j + 1)) := mul_le_mul_of_nonneg_right q2 q1
        _ = _ := by ring
    have S2 : ε * S ≤ 1 / 2 := by
      have := hs 0 (Nat.succ_pos D)
      rw [Finset.sum_range_succ'] at this
      refine le_trans (mul_le_mul_of_nonneg_left ?_ e0.le) this
      linarith [tn 0 0 (by omega) (by omega)]
    have S3 : 0 ≤ ε * S := mul_nonneg e0.le S0
    refine ⟨fun j => Nat.casesOn j ((1 - ε * S) / a) fun j => ε * l j, fun i hi => ?_, fun i hi => ?_⟩
    · rcases i with _ | i
      · refine ⟨?_, ?_⟩
        · show ε ^ 0 / (2 * a) ≤ (1 - ε * S) / a
          rw [pow_zero, div_le_div_iff₀ (by positivity) p0]; nlinarith
        · show (1 - ε * S) / a ≤ ε ^ 0 / a
          rw [pow_zero]; exact div_le_div_of_nonneg_right (by linarith) p0.le
      · have q := l1 i (by omega)
        refine ⟨?_, ?_⟩
        · show ε ^ (i + 1) / (2 * A (i + 1) (x (i + 1))) ≤ ε * l i
          have q1 := mul_le_mul_of_nonneg_left q.1 e0.le
          rw [pow_succ']; rwa [← mul_div_assoc] at q1
        · show ε * l i ≤ ε ^ (i + 1) / A (i + 1) (x (i + 1))
          have q1 := mul_le_mul_of_nonneg_left q.2 e0.le
          rw [pow_succ']; rwa [← mul_div_assoc] at q1
    · rw [Finset.sum_range_succ']
      show A i (∑ j ∈ Finset.range D, (ε * l j) • x (j + 1) + ((1 - ε * S) / a) • x 0) = _
      have e : ∑ j ∈ Finset.range D, (ε * l j) • x (j + 1) = ε • ∑ j ∈ Finset.range D, l j • x (j + 1) := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _
      rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rcases i with _ | i
      · have : A 0 (∑ j ∈ Finset.range D, l j • x (j + 1)) = S := by
          rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
        rw [this, ← ha, div_mul_cancel₀ _ p0.ne', if_pos (Nat.succ_pos D), pow_zero]; ring
      · have := l2 i (by omega)
        rw [h0 (i + 1) 0 (Nat.succ_pos i) hi, mul_zero, add_zero, this]
        by_cases k : i < D
        · rw [if_pos k, if_pos (by omega), pow_succ, mul_comm]
        · rw [if_neg k, if_neg (by omega), mul_zero]

variable {D : ℕ}

section

variable {V T G : Type} [Fintype V] {st : T → Set V} {r : T → ℕ} {c : G → ℕ → T}

variable {x : V → Eh D} {al : T → Dual ℝ (Eh D)}

section

variable [Fintype T] [Fintype G] {L : Type}

/-- LEMMA 1 at ONE number eps with the properties of the corners and of the chains -/
theorem realE (M : Gm st x al) (P : Pos D st r c) (hD : 0 < D) (C : Comb D G (T ⊕ Unit) L V) (hH : ∀ g (m : Fin (D + 1)), C.Hv g m = if m.1 < D then .inl (c g m.1) else .inr ())
    (hZ : ∀ τ b, C.Zn (.inl τ) b ↔ b ∈ st τ) (hZ' : ∀ o b, ¬ C.Zn (.inr o) b) {ε : ℝ} (e0' : 0 < ε)
    (hw : ∀ g : G, ∃ w : Eh D, w.1 = 1 ∧ (∀ i, i < D → al (c g i) w = ee D ε (i + 1)) ∧ ∀ σ, (∀ i, i < D → c g i ≠ σ) → ee D ε (r σ) < al σ w)
    (hch : ∀ σ τ : T, ∀ (w : Eh D) (t : ℝ), 0 < t → t ≤ w.1 → (∀ ρ, ee D ε (r ρ) * t ≤ al ρ w) → al σ w = ee D ε (r σ) * t → al τ w = ee D ε (r τ) * t → st σ ⊆ st τ ∨ st τ ⊆ st σ) :
    ∃ u : G → Fin (D + 2) → ℝ, Rlz C (Hf r al ε) (pht D) (sht D) u fun b => Prm.em (x b) 0 := by
  classical
  choose w w1 w2 w3 using hw
  -- which forms lie at a corner
  have Hm : ∀ g n, (∃ m, C.Hv g m = n) ↔ match n with | .inl τ => ∃ i, i < D ∧ c g i = τ | .inr _ => True := by
    rintro g (τ | o)
    · constructor
      · rintro ⟨m, hm⟩
        rw [hH] at hm
        split_ifs at hm with k
        exact ⟨m.1, k, Sum.inl_injective hm⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, by omega⟩, by rw [hH, ite_eq_left (show (⟨i, by omega⟩ : Fin (D + 1)).1 < D from hi)]⟩
    · exact iff_of_true ⟨Fin.last D, by rw [hH, ite_eq_right (by simp)]⟩ trivial
  have uk : ∀ g y, (∀ m, Hf r al ε (C.Hv g m) ⬝ᵥ y = 0) → y = tt y • Prm.em (w g) 1 := fun g y hy => by
    have a1 : ∀ i, i < D → al (c g i) (pr y) = ee D ε (i + 1) * tt y := fun i hi => by
      obtain ⟨m, hm⟩ := (Hm g (.inl (c g i))).2 ⟨i, hi, rfl⟩
      have := hy m; rw [hm, Hf_t, P.cr g i hi] at this; linarith
    have a2 : (pr y).1 = tt y := by
      obtain ⟨m, hm⟩ := (Hm g (.inr ())).2 trivial
      have := hy m; rw [hm, Hf_p] at this; linarith
    have : pr y - tt y • w g = 0 := Gm.inj M P hD g (by rw [Prod.fst_sub, Prod.smul_fst, w1, a2, smul_eq_mul, mul_one, sub_self]) fun i hi => by
      rw [map_sub, map_smul, a1 i hi, w2 g i hi, smul_eq_mul]; ring
    exact pr_ext (by rw [pr_smul, pr_em]; exact sub_eq_zero.1 this) (by rw [tt_smul, tt_em, mul_one])
  refine ⟨fun g => Prm.em (w g) 1, fun n g => ?_, fun g y hy => ⟨tt y, uk g y hy⟩, fun g => by rw [pht_dot, tt_em]; exact one_pos, fun g => by rw [sht_dot, pr_em, w1], fun n b => ?_, fun b => by rw [pht_dot, tt_em],
    fun b => by rw [sht_dot, pr_em, M.one], fun b y hy => ?_, fun y hy => ?_, fun y h1 h2 => ?_⟩
  · rw [Hm]
    rcases n with τ | o
    · rw [Hf_t, pr_em, tt_em, mul_one]
      by_cases k : ∃ i, i < D ∧ c g i = τ
      · obtain ⟨i, hi, rfl⟩ := k
        rw [w2 g i hi, P.cr g i hi, sub_self]; exact ⟨le_rfl, iff_of_true rfl ⟨i, hi, rfl⟩⟩
      · have := w3 g τ fun i hi q => k ⟨i, hi, q⟩
        exact ⟨by linarith, iff_of_false (by intro q; linarith) k⟩
    · rw [Hf_p, pr_em, tt_em, w1, sub_self]; exact ⟨le_rfl, iff_of_true rfl trivial⟩
  · rcases n with τ | o
    · rw [Hf_t, pr_em, tt_em, mul_zero, sub_zero, hZ]; exact M.nn τ b
    · rw [Hf_p, pr_em, tt_em, M.one, sub_zero]; exact ⟨zero_le_one, iff_of_false one_ne_zero (hZ' o b)⟩
  · -- the forms at a bottom vertex
    obtain ⟨g, g', i, hi, hne, b1, b2⟩ := P.two b
    have al1 : ∀ g, b ∈ st (c g 0) → pr y = tt y • w g + ((pr y).1 - tt y) • x b := fun g hb => by
      refine sub_eq_zero.1 (Gm.inj M P hD g (by simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, w1, M.one, smul_eq_mul]; ring) fun i hi => ?_)
      have hb' := P.cm g 0 i (Nat.zero_le _) hi hb
      have := hy (.inl (c g i)) ((hZ _ _).2 hb')
      rw [Hf_t, P.cr g i hi] at this
      rw [map_sub, map_add, map_smul, map_smul, w2 g i hi, (M.nn _ _).2.2 hb', smul_zero, smul_eq_mul]; linarith
    have t0 : tt y = 0 := by
      by_contra k
      have e := (al1 g b1).symm.trans (al1 g' b2)
      have e' : w g = w g' := smul_right_injective _ k (add_right_cancel e)
      have a1 := w3 g (c g' i) fun j hj q => hne (by
        have := P.cr g j hj; rw [q, P.cr g' i hi] at this
        obtain rfl : i = j := by omega
        exact q)
      rw [e', w2 g' i hi, P.cr g' i hi] at a1
      exact lt_irrefl _ a1
    refine ⟨(pr y).1, pr_ext ?_ (by rw [tt_smul, tt_em, t0, mul_zero])⟩
    have := al1 g b1
    rw [t0, zero_smul, zero_add, sub_zero] at this
    rw [pr_smul, pr_em]; exact this
  · -- forms that are 0 at the bottom
    let Df : Dual ℝ (Eh D) := y 0 • LinearMap.fst ℝ ℝ (Fin D → ℝ) + ∑ k : Fin D, y k.castSucc.succ • (LinearMap.proj k ∘ₗ LinearMap.snd ℝ ℝ (Fin D → ℝ))
    have hD' : ∀ w, Df w = y ⬝ᵥ Prm.em w 0 := fun w => by
      rw [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp [Df, Prm.em, LinearMap.sum_apply]
    have D0 := M.sp Df fun b => by rw [hD']; exact hy b
    have z : ∀ w, y ⬝ᵥ Prm.em w 0 = 0 := fun w => by rw [← hD', D0]; rfl
    refine ⟨tt y, pr_ext (Prod.ext ?_ (funext fun k => ?_)) (by simp [tt, pht])⟩
    · have := hD' (1, 0); rw [D0] at this
      have e : Df (1, 0) = y 0 := by simp [Df, LinearMap.sum_apply]
      rw [D0] at e
      show y 0 = _
      rw [← e]; simp [pr, pht]
    · have e : Df (0, Pi.single k 1) = y k.castSucc.succ := by simp [Df, LinearMap.sum_apply, Pi.single_apply]
      rw [D0] at e
      show y k.castSucc.succ = _
      rw [← e]
      have : k.castSucc.succ ≠ Fin.last (D + 1) := by rw [← Fin.succ_last]; exact fun q => (Fin.castSucc_lt_last k).ne (Fin.succ_injective _ q)
      simp [pr, pht, this]
  · -- generation
    have fst0 : ∀ v : Eh D, (∀ τ, 0 ≤ al τ v) → v.1 = 0 → v = 0 := fun v hv h => by
      obtain ⟨a, a0, rfl⟩ := M.gen v hv
      rw [Prod.fst_sum] at h
      have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => by rw [Prod.smul_fst, M.one, smul_eq_mul, mul_one]; exact a0 b).1 h
      exact Finset.sum_eq_zero fun b hb => by
        have h1 := this b hb
        rw [Prod.smul_fst, M.one, smul_eq_mul, mul_one] at h1; rw [h1, zero_smul]
    refine raysB (κ := Option (T ⊕ Unit)) (fun o => o.elim (pht D) (Hf r al ε)) ?_
      (fun y => ∃ (a : G → ℝ) (d : V → ℝ), (∀ v, 0 ≤ a v) ∧ (∀ b, 0 ≤ d b) ∧ y = ∑ v, a v • Prm.em (w v) 1 + ∑ b, d b • Prm.em (x b) 0) ?_ ?_ ?_ ?_ y (by rintro (_ | m); exacts [h2, h1 m])
    · intro y hy
      have h4 : tt y = 0 := (pht_dot y).symm.trans (hy none)
      have h5 : ∀ τ, al τ (pr y) = 0 := fun τ => by have : Hf r al ε (.inl τ) ⬝ᵥ y = 0 := hy (some (.inl τ)); rw [Hf_t, h4] at this; linarith
      have h6 : (pr y).1 = 0 := by have : Hf r al ε (.inr ()) ⬝ᵥ y = 0 := hy (some (.inr ())); rw [Hf_p, h4, sub_zero] at this; exact this
      exact pr_ext (fst0 _ (fun τ => (h5 τ).ge) h6) h4
    · exact ⟨0, 0, fun _ => le_rfl, fun _ => le_rfl, by simp⟩
    · rintro y y' ⟨a, d, c0, d0, rfl⟩ ⟨a', d', c0', d0', rfl⟩
      refine ⟨a + a', d + d', fun v => add_nonneg (c0 v) (c0' v), fun v => add_nonneg (d0 v) (d0' v), ?_⟩
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
    · rintro t y t0 ⟨a, d, c0, d0, rfl⟩
      refine ⟨fun v => t * a v, fun v => t * d v, fun v => mul_nonneg t0 (c0 v), fun v => mul_nonneg t0 (d0 v), ?_⟩
      simp only [smul_add, Finset.smul_sum, smul_smul]
    · intro y y0 hy hx
      have h4 : 0 ≤ tt y := (hy none).trans_eq (pht_dot y)
      have hm : ∀ n, 0 ≤ Hf r al ε n ⬝ᵥ y := fun n => hy (some n)
      have hτ : ∀ τ, ee D ε (r τ) * tt y ≤ al τ (pr y) := fun τ => by have := hm (.inl τ); rw [Hf_t] at this; linarith
      by_cases t0 : tt y = 0
      · obtain ⟨d, d0, hd⟩ := M.gen (pr y) fun τ => (mul_nonneg (ee_nn e0' _) h4).trans (hτ τ)
        refine ⟨0, d, fun _ => le_rfl, d0, ?_⟩
        simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
        refine pr_ext ?_ ?_
        · rw [pr_sum, hd]; exact Finset.sum_congr rfl fun b _ => by rw [pr_smul, pr_em]
        · rw [t0, tt, Finset.sum_apply]; exact (Finset.sum_eq_zero fun b _ => by show tt (d b • Prm.em (x b) 0) = 0; rw [tt_smul, tt_em, mul_zero]).symm
      · have tp : 0 < tt y := lt_of_le_of_ne h4 (Ne.symm t0)
        have tw : tt y ≤ (pr y).1 := by have := hm (.inr ()); rw [Hf_p] at this; linarith
        -- the zero forms and their ranks
        let Z : Finset (T ⊕ Unit) := Finset.univ.filter fun n => Hf r al ε n ⬝ᵥ y = 0
        let φ : T ⊕ Unit → ℕ := Sum.elim (fun τ => r τ - 1) fun _ => D
        have zt : ∀ τ, (.inl τ : T ⊕ Unit) ∈ Z ↔ al τ (pr y) = ee D ε (r τ) * tt y := fun τ => by simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, Hf_t]; exact sub_eq_zero
        have cmpr : ∀ σ τ, (.inl σ : T ⊕ Unit) ∈ Z → (.inl τ : T ⊕ Unit) ∈ Z → r σ ≤ r τ → st σ ⊆ st τ := fun σ τ h1 h2 h3 => by
          rcases hch σ τ (pr y) (tt y) tp tw hτ ((zt σ).1 h1) ((zt τ).1 h2) with q | q
          · exact q
          · have := P.rl _ _ q
            rw [this.2 (le_antisymm this.1 h3)]
        have φi : Set.InjOn φ Z := by
          rintro (σ | o) h1 (τ | o') h2 h
          · have a1 := (P.r1 σ).1; have a2 := (P.r1 τ).1
            have e : r σ = r τ := by change r σ - 1 = r τ - 1 at h; omega
            rw [(P.rl _ _ (cmpr σ τ h1 h2 e.le)).2 e]
          · have a1 := P.r1 σ; change r σ - 1 = D at h; omega
          · have a1 := P.r1 τ; change D = r τ - 1 at h; omega
          · rfl
        have φr : Z.image φ ⊆ Finset.range (D + 1) := by
          intro n hn
          obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
          rcases m with τ | o
          · have := P.r1 τ; exact Finset.mem_range.2 (show r τ - 1 < D + 1 by omega)
          · exact Finset.mem_range.2 (Nat.lt_succ_self D)
        have card : D + 1 ≤ Z.card := by
          by_contra q
          obtain ⟨z, z1, z2⟩ := moreB (m := D + 2) (Hf r al ε) Z (by omega) y0
          obtain ⟨a, ha⟩ := hx z (by
            rintro (_ | n) k
            · exact absurd ((pht_dot y).symm.trans k) t0
            · exact z1 n (Finset.mem_filter.2 ⟨Finset.mem_univ n, k⟩))
          exact z2 a ha
        have im : Z.image φ = Finset.range (D + 1) := Finset.eq_of_subset_of_card_le φr (by rw [Finset.card_range, Finset.card_image_of_injOn φi]; exact card)
        have ex : ∀ i, i < D → ∃ τ, (.inl τ : T ⊕ Unit) ∈ Z ∧ r τ = i + 1 := fun i hi => by
          have : i ∈ Z.image φ := by rw [im]; exact Finset.mem_range.2 (by omega)
          obtain ⟨m, m1, m2⟩ := Finset.mem_image.1 this
          rcases m with τ | o
          · have := P.r1 τ; exact ⟨τ, m1, by change r τ - 1 = i at m2; omega⟩
          · change D = i at m2; omega
        have ptop : (.inr () : T ⊕ Unit) ∈ Z := by
          have : D ∈ Z.image φ := by rw [im]; exact Finset.mem_range.2 (Nat.lt_succ_self D)
          obtain ⟨m, m1, m2⟩ := Finset.mem_image.1 this
          rcases m with τ | o
          · have := P.r1 τ; change r τ - 1 = D at m2; omega
          · exact m1
        have ex' : ∀ i, ∃ τ, i < D → (.inl τ : T ⊕ Unit) ∈ Z ∧ r τ = i + 1 := fun i => by
          by_cases hi : i < D
          · obtain ⟨τ, h⟩ := ex i hi; exact ⟨τ, fun _ => h⟩
          · obtain ⟨τ, h⟩ := ex 0 hD; exact ⟨τ, fun q => absurd q hi⟩
        choose d hd using ex'
        obtain ⟨g, hg⟩ := P.full d (fun i hi => (hd i hi).2) fun i j hij hj => cmpr _ _ (hd i (by omega)).1 (hd j hj).1 (by rw [(hd i (by omega)).2, (hd j hj).2]; omega)
        have hv := uk g y fun m => by
          have : ∀ n, n ∈ Z → Hf r al ε n ⬝ᵥ y = 0 := fun n hn => (Finset.mem_filter.1 hn).2
          rw [hH]; split_ifs with k
          · rw [hg _ k]; exact this _ (hd _ k).1
          · exact this _ ptop
        refine ⟨Pi.single g (tt y), 0, fun v => ?_, fun _ => le_rfl, ?_⟩
        · by_cases k : v = g
          · subst k; rw [Pi.single_eq_same]; exact h4
          · rw [Pi.single_eq_of_ne k]
        · conv_lhs => rw [hv]
          rw [Finset.sum_eq_single g (fun v _ k => by rw [Pi.single_eq_of_ne k, zero_smul]) (by simp)]; simp

end

variable {σ : Type} {E0 H0 : Finset (MvPolynomial σ ℚ)} {xx : Basic E0 H0 → V → Eh D} {aa : Basic E0 H0 → T → Dual ℝ (Eh D)}

/-- a corner of a flag and one face: a regular bound for eps -/
theorem corner_fam (M : ∀ y, Gm st (xx y) (aa y)) (xr : ∀ τ b, Reg E0 H0 fun y => aa y τ (xx y b)) (P : Pos D st r c) (hD : 0 < D) (g : G) (σ : T) :
    ∃ δ : Basic E0 H0 → ℝ, Reg E0 H0 δ ∧ ∀ y, 0 < δ y ∧ ∀ ε : ℝ, 0 < ε → ε < δ y → ∃ w : Eh D, w.1 = 1 ∧ (∀ i, i < D → aa y (c g i) w = ee D ε (i + 1)) ∧
      ((∀ i, i < D → c g i ≠ σ) → ee D ε (r σ) < aa y σ w) := by
  classical
  obtain ⟨b, b1, b2, b3⟩ := P.steps g (st σ) (P.out hD g)
  let W : Basic E0 H0 → ℕ → ℕ → ℝ := fun y i j => Af (aa y) (c g) i (xx y (b j))
  have Wr : ∀ i j, Reg E0 H0 fun y => W y i j := fun i j => by
    rcases i with _ | i
    · have : (fun y => W y 0 j) = fun _ => 1 := funext fun y => (M y).one _
      rw [this]; exact Reg.one
    · exact xr _ _
  have W0 : ∀ y i j, j < i → i ≤ D → W y i j = 0 := fun y i j hij hi => by
    rcases i with _ | i
    · omega
    · exact ((M y).nn _ _).2.2 (P.cm g j i (by omega) (by omega) (b1 j (by omega)))
  have Wp : ∀ y i, i < D → 0 < W y i i := fun y i hi => by
    rcases i with _ | i
    · show 0 < (xx y (b 0)).1; rw [(M y).one]; exact one_pos
    · exact lt_of_le_of_ne ((M y).nn _ _).1 fun q => b2 (i + 1) i (Nat.lt_succ_self i) (by omega) (((M y).nn _ _).2.1 q.symm)
  have Wn : ∀ y i j, 0 ≤ W y i j := fun y i j => by
    rcases i with _ | i
    · show 0 ≤ (xx y (b j)).1; rw [(M y).one]; exact zero_le_one
    · exact ((M y).nn _ _).1
  have two : Reg E0 H0 fun _ => (2 : ℝ) := by simpa using Reg.const (E := E0) (H := H0) 2
  -- the bound of the system
  let S : Fin D → Basic E0 H0 → ℝ := fun i y => ∑ j ∈ Finset.range D, W y i j / (if j < D then W y j j else 1)
  have Se : ∀ (i : Fin D) y, S i y = ∑ j ∈ Finset.range D, W y i j / W y j j := fun i y => Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.1 hj)]
  have Sr : ∀ i, Reg E0 H0 (S i) := fun i => Reg.sum _ fun j => by
    split_ifs with q
    · exact (Wr _ _).div (Wr _ _) fun y => (Wp y j q).ne'
    · exact (Wr _ _).div Reg.one fun y => one_ne_zero
  have S0 : ∀ i y, 0 ≤ S i y := fun i y => by rw [Se]; exact Finset.sum_nonneg fun j _ => div_nonneg (Wn _ _ _) (Wn _ _ _)
  by_cases hσ : ∀ i, i < D → c g i ≠ σ
  · have ex : ∃ j, j < D ∧ ¬ st (c g j) ⊆ st σ := by
      refine ⟨D - 1, by omega, fun q => ?_⟩
      have h1 := P.rl _ _ q
      have h2 := P.cr g (D - 1) (by omega)
      have h3 := (P.r1 σ).2
      exact hσ (D - 1) (by omega) (h1.2 (by omega))
    obtain ⟨j, ⟨hj, hj1⟩, hm⟩ : ∃ j, (j < D ∧ ¬ st (c g j) ⊆ st σ) ∧ ∀ i, i < j → st (c g i) ⊆ st σ := by
      refine ⟨Nat.find ex, Nat.find_spec ex, fun i hi => ?_⟩
      have := Nat.find_min ex hi
      by_contra q
      exact this ⟨hi.trans (Nat.find_spec ex).1, q⟩
    have pj : ∀ y, 0 < aa y σ (xx y (b j)) := fun y => lt_of_le_of_ne ((M y).nn _ _).1 fun q => b3 j hj hj1 hm (((M y).nn _ _).2.1 q.symm)
    have rj : j < r σ := by
      rcases j with _ | j
      · exact (P.r1 σ).1
      · have h1 := P.rl _ _ (hm j (Nat.lt_succ_self j))
        rw [P.cr g j (by omega)] at h1
        exact lt_of_le_of_ne h1.1 fun q => hσ j (by omega) (h1.2 q)
    let gg : Option (Fin D) → Basic E0 H0 → ℝ := fun o y => o.elim (aa y σ (xx y (b j)) / (2 * W y j j)) fun i => 1 / (2 * (1 + S i y))
    obtain ⟨δ, δr, hδ⟩ := fam_low gg (by
      rintro (_ | i)
      · exact (xr _ _).div (two.mul (Wr _ _)) fun y => (mul_pos two_pos (Wp y j hj)).ne'
      · exact Reg.one.div (two.mul (Reg.one.add (Sr i))) fun y => by have := S0 i y; positivity) (by
      rintro (_ | i) y
      · exact div_pos (pj y) (mul_pos two_pos (Wp y j hj))
      · show 0 < 1 / (2 * (1 + S i y)); have := S0 i y; positivity)
    refine ⟨δ, δr, fun y => ⟨(hδ y).1, fun ε e0 e1 => ?_⟩⟩
    have e1' : ε < 1 := e1.trans_le (hδ y).2.1
    obtain ⟨l, l1, l2⟩ := triE e0 e1'.le D (fun j => xx y (b j)) (Af (aa y) (c g)) (W0 y) (Wp y) (fun i j _ _ => Wn y i j) fun i hi => by
      have h1 : ε < 1 / (2 * (1 + S ⟨i, hi⟩ y)) := e1.trans ((hδ y).2.2 (some ⟨i, hi⟩))
      have h2 := S0 ⟨i, hi⟩ y
      rw [lt_div_iff₀ (by positivity)] at h1
      have h3 := Se ⟨i, hi⟩ y
      change ε * ∑ j ∈ Finset.range D, W y i j / W y j j ≤ 1 / 2
      rw [← h3]; nlinarith
    have e2 : ε < aa y σ (xx y (b j)) / (2 * W y j j) := e1.trans ((hδ y).2.2 none)
    refine ⟨_, by have := l2 0 (Nat.zero_le _); rwa [if_pos hD, pow_zero] at this, fun i hi => l2 (i + 1) (by omega), fun _ => ?_⟩
    have ln : ∀ i, i < D → 0 ≤ l i := fun i hi => (div_nonneg (by positivity) (mul_nonneg two_pos.le (Wn y i i))).trans (l1 i hi).1
    have q1 : l j * aa y σ (xx y (b j)) ≤ aa y σ (∑ i ∈ Finset.range D, l i • xx y (b i)) := by
      rw [map_sum]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => aa y σ (l i • xx y (b i))) (fun i hi => ?_) (Finset.mem_range.2 hj))
      · show _ = aa y σ (l j • xx y (b j)); rw [map_smul, smul_eq_mul]
      · show 0 ≤ aa y σ (l i • xx y (b i))
        rw [map_smul, smul_eq_mul]; exact mul_nonneg (ln i (Finset.mem_range.1 hi)) ((M y).nn _ _).1
    refine lt_of_lt_of_le ?_ q1
    have q2 := ee_le (D := D) e0 e1' rj
    have q3 : ee D ε j = ε ^ j := if_pos hj
    rw [q3] at q2
    have q4 : 0 < ε ^ j := by positivity
    have q5 := mul_le_mul_of_nonneg_right (l1 j hj).1 (pj y).le
    have q6 := mul_lt_mul_of_pos_right e2 q4
    have q7 : ε ^ j / (2 * W y j j) * aa y σ (xx y (b j)) = aa y σ (xx y (b j)) / (2 * W y j j) * ε ^ j := by ring
    exact lt_of_le_of_lt q2 (q6.trans_le (q7.symm.le.trans q5))
  · let gg : Fin D → Basic E0 H0 → ℝ := fun i y => 1 / (2 * (1 + S i y))
    obtain ⟨δ, δr, hδ⟩ := fam_low gg (fun i => Reg.one.div (two.mul (Reg.one.add (Sr i))) fun y => by have := S0 i y; positivity) fun i y => by
      show 0 < 1 / (2 * (1 + S i y)); have := S0 i y; positivity
    refine ⟨δ, δr, fun y => ⟨(hδ y).1, fun ε e0 e1 => ?_⟩⟩
    have e1' : ε < 1 := e1.trans_le (hδ y).2.1
    obtain ⟨l, l1, l2⟩ := triE e0 e1'.le D (fun j => xx y (b j)) (Af (aa y) (c g)) (W0 y) (Wp y) (fun i j _ _ => Wn y i j) fun i hi => by
      have h1 : ε < 1 / (2 * (1 + S ⟨i, hi⟩ y)) := e1.trans ((hδ y).2.2 ⟨i, hi⟩)
      have h2 := S0 ⟨i, hi⟩ y
      rw [lt_div_iff₀ (by positivity)] at h1
      have h3 := Se ⟨i, hi⟩ y
      change ε * ∑ j ∈ Finset.range D, W y i j / W y j j ≤ 1 / 2
      rw [← h3]; nlinarith
    exact ⟨_, by have := l2 0 (Nat.zero_le _); rwa [if_pos hD, pow_zero] at this, fun i hi => l2 (i + 1) (by omega), fun q => absurd q hσ⟩

/-- two faces: a regular bound for eps -/
theorem chain_fam (M : ∀ y, Gm st (xx y) (aa y)) (xr : ∀ τ b, Reg E0 H0 fun y => aa y τ (xx y b)) (P : Pos D st r c) (hD : 0 < D) (σ τ : T) :
    ∃ δ : Basic E0 H0 → ℝ, Reg E0 H0 δ ∧ ∀ y, 0 < δ y ∧ ∀ ε : ℝ, 0 < ε → ε < δ y → ∀ (w : Eh D) (t : ℝ), 0 < t → t ≤ w.1 → (∀ ρ, ee D ε (r ρ) * t ≤ aa y ρ w) →
      aa y σ w = ee D ε (r σ) * t → aa y τ w = ee D ε (r τ) * t → st σ ⊆ st τ ∨ st τ ⊆ st σ := by
  classical
  by_cases hc : st σ ⊆ st τ ∨ st τ ⊆ st σ
  · exact ⟨fun _ => 1, Reg.one, fun y => ⟨one_pos, fun ε _ _ w t _ _ _ _ _ => hc⟩⟩
  push Not at hc
  -- a form f with the bound e(i), i less than both ranks
  obtain ⟨f, i, i1, i2, i3, hf, fr, f0, fz⟩ : ∃ (f : Basic E0 H0 → Dual ℝ (Eh D)) (i : ℕ), i < r σ ∧ i < r τ ∧ i < D ∧ (∀ y (ε : ℝ) (w : Eh D) (t : ℝ), t ≤ w.1 → (∀ ρ, ee D ε (r ρ) * t ≤ aa y ρ w) → ee D ε i * t ≤ f y w) ∧
      (∀ b, Reg E0 H0 fun y => f y (xx y b)) ∧ (∀ y b, 0 ≤ f y (xx y b)) ∧ ∀ y b, b ∈ st σ → b ∈ st τ → f y (xx y b) = 0 := by
    by_cases hi : (st σ ∩ st τ).Nonempty
    · obtain ⟨ρ, hρ⟩ := P.int σ τ hi
      have a1 := P.rl ρ σ (by rw [hρ]; exact Set.inter_subset_left)
      have a2 := P.rl ρ τ (by rw [hρ]; exact Set.inter_subset_right)
      have b1 : r ρ < r σ := lt_of_le_of_ne a1.1 fun q => hc.1 (by rw [← a1.2 q, hρ]; exact Set.inter_subset_right)
      have b2 : r ρ < r τ := lt_of_le_of_ne a2.1 fun q => hc.2 (by rw [← a2.2 q, hρ]; exact Set.inter_subset_left)
      exact ⟨fun y => aa y ρ, r ρ, b1, b2, by have := (P.r1 σ).2; omega, fun y ε w t _ h => h ρ, xr ρ, fun y b => ((M y).nn ρ b).1, fun y b h1 h2 => ((M y).nn ρ b).2.2 (by rw [hρ]; exact ⟨h1, h2⟩)⟩
    · refine ⟨fun _ => LinearMap.fst ℝ ℝ (Fin D → ℝ), 0, (P.r1 σ).1, (P.r1 τ).1, hD, fun y ε w t h _ => ?_, fun b => ?_, fun y b => ?_, fun y b h1 h2 => absurd ⟨b, h1, h2⟩ hi⟩
      · have : ee D ε 0 = 1 := by unfold ee; rw [if_pos hD, pow_zero]
        rw [this, one_mul]; exact h
      · have : (fun y => (LinearMap.fst ℝ ℝ (Fin D → ℝ)) (xx y b)) = fun _ => 1 := funext fun y => (M y).one b
        rw [this]; exact Reg.one
      · show 0 ≤ (xx y b).1; rw [(M y).one]; exact zero_le_one
  have hp : ∀ y b, ¬ (b ∈ st σ ∧ b ∈ st τ) → 0 < aa y σ (xx y b) + aa y τ (xx y b) := fun y b q => by
    refine lt_of_le_of_ne (add_nonneg ((M y).nn _ _).1 ((M y).nn _ _).1) fun e => q ?_
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg ((M y).nn σ b).1 ((M y).nn τ b).1).1 e.symm
    exact ⟨((M y).nn _ _).2.1 h1, ((M y).nn _ _).2.1 h2⟩
  let C : Basic E0 H0 → ℝ := fun y => 1 + ∑ b, if b ∈ st σ ∧ b ∈ st τ then 0 else f y (xx y b) / (aa y σ (xx y b) + aa y τ (xx y b))
  have cn : ∀ y, ∀ b ∈ (Finset.univ : Finset V), 0 ≤ if b ∈ st σ ∧ b ∈ st τ then 0 else f y (xx y b) / (aa y σ (xx y b) + aa y τ (xx y b)) := fun y b _ => by
    split_ifs with q
    exacts [le_rfl, div_nonneg (f0 y b) (hp y b q).le]
  have C0 : ∀ y, 0 < C y := fun y => by have := Finset.sum_nonneg (cn y); simp only [C]; linarith
  have Cr : Reg E0 H0 C := Reg.one.add (Reg.sum _ fun b => by
    split_ifs with q
    · exact Reg.zero
    · exact (fr b).div ((xr _ _).add (xr _ _)) fun y => (hp y b q).ne')
  have two : Reg E0 H0 fun _ => (2 : ℝ) := by simpa using Reg.const (E := E0) (H := H0) 2
  have hC : ∀ y w, (∀ ρ, 0 ≤ aa y ρ w) → f y w ≤ C y * (aa y σ w + aa y τ w) := fun y w hw => by
    obtain ⟨a, a0, rfl⟩ := (M y).gen w hw
    rw [map_sum, map_sum, map_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_add]
    have k1 : f y (xx y b) ≤ C y * (aa y σ (xx y b) + aa y τ (xx y b)) := by
      by_cases q : b ∈ st σ ∧ b ∈ st τ
      · rw [fz y b q.1 q.2]; exact mul_nonneg (C0 y).le (add_nonneg ((M y).nn _ _).1 ((M y).nn _ _).1)
      · have h1 := Finset.single_le_sum (cn y) (Finset.mem_univ b)
        rw [if_neg q] at h1
        have h2 : f y (xx y b) / (aa y σ (xx y b) + aa y τ (xx y b)) ≤ C y := by simp only [C]; linarith
        rwa [div_le_iff₀ (hp y b q)] at h2
    have := mul_le_mul_of_nonneg_left k1 (a0 b)
    linarith
  obtain ⟨δ, δr, hδ⟩ := fam_low (fun (_ : Unit) y => 1 / (2 * C y)) (fun _ => Reg.one.div (two.mul Cr) fun y => by have := C0 y; positivity) fun _ y => by have := C0 y; positivity
  refine ⟨δ, δr, fun y => ⟨(hδ y).1, fun ε e0 e1 w t t0 tw h h1 h2 => ?_⟩⟩
  exfalso
  have e1' : ε < 1 := e1.trans_le (hδ y).2.1
  have e2 : ε < 1 / (2 * C y) := e1.trans ((hδ y).2.2 ())
  have p0 := ee_pos (D := D) e0 i3
  have q1 := hf y ε w t tw h
  have q2 := hC y w fun ρ => (mul_nonneg (ee_nn e0 _) t0.le).trans (h ρ)
  rw [h1, h2] at q2
  have q3 := ee_le (D := D) e0 e1' i1
  have q4 := ee_le (D := D) e0 e1' i2
  have C1 := C0 y
  rw [lt_div_iff₀ (by positivity)] at e2
  have q5 : C y * (ee D ε (r σ) * t + ee D ε (r τ) * t) ≤ (ε * (2 * C y)) * (ee D ε i * t) := by
    have : ee D ε (r σ) * t + ee D ε (r τ) * t ≤ 2 * (ε * ee D ε i) * t := by nlinarith
    calc _ ≤ C y * (2 * (ε * ee D ε i) * t) := mul_le_mul_of_nonneg_left this C1.le
      _ = _ := by ring
  have q6 := mul_lt_mul_of_pos_right e2 (mul_pos p0 t0)
  linarith

/-- THE PRISM OF A FAMILY: one regular number eps > 0 for all states -/
theorem real_fam [Fintype T] [Fintype G] {L : Type} (M : ∀ y, Gm st (xx y) (aa y)) (xr : ∀ τ b, Reg E0 H0 fun y => aa y τ (xx y b)) (P : Pos D st r c) (hD : 0 < D) (C : Comb D G (T ⊕ Unit) L V)
    (hH : ∀ g (m : Fin (D + 1)), C.Hv g m = if m.1 < D then .inl (c g m.1) else .inr ()) (hZ : ∀ τ b, C.Zn (.inl τ) b ↔ b ∈ st τ) (hZ' : ∀ o b, ¬ C.Zn (.inr o) b) :
    ∃ ε : Basic E0 H0 → ℝ, Reg E0 H0 ε ∧ ∀ y, 0 < ε y ∧ ∃ u : G → Fin (D + 2) → ℝ, Rlz C (Hf r (aa y) (ε y)) (pht D) (sht D) u fun b => Prm.em (xx y b) 0 := by
  choose δ1 r1 h1 using fun p : G × T => corner_fam M xr P hD p.1 p.2
  choose δ2 r2 h2 using fun p : T × T => chain_fam M xr P hD p.1 p.2
  obtain ⟨ε, εr, hε⟩ := fam_low (Sum.elim δ1 δ2) (by rintro (p | p); exacts [r1 p, r2 p]) (by rintro (p | p) y; exacts [(h1 p y).1, (h2 p y).1])
  refine ⟨ε, εr, fun y => ⟨(hε y).1, realE (M y) P hD C hH hZ hZ' (hε y).1 (fun g => ?_) fun σ τ => (h2 (σ, τ) y).2 _ (hε y).1 ((hε y).2.2 (.inr (σ, τ)))⟩⟩
  choose w w1 w2 w3 using fun σ => (h1 (g, σ) y).2 _ (hε y).1 ((hε y).2.2 (.inl (g, σ)))
  refine ⟨w (c g 0), w1 _, w2 _, fun σ hσ => ?_⟩
  have : w (c g 0) - w σ = 0 := (M y).inj P hD g (by rw [Prod.fst_sub, w1, w1, sub_self]) fun i hi => by rw [map_sub, w2 _ i hi, w2 _ i hi, sub_self]
  rw [sub_eq_zero.1 this]; exact w3 σ hσ

end

end PT4.Fdm
