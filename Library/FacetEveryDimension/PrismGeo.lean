/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Triang

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
LEMMA 1 IN EVERY DIMENSION, GEOMETRY: the truncated prism over a D-polytope has the table `Rlz`.
WORDS. `Pos`: names T of the faces (neither empty nor all) with vertex sets st and ranks r (dimension + 1), 1 <= r <= D, and names G of the complete flags c g 0 < .. < c g (D-1). `Gm`: vectors x_b with first coordinate 1 and forms al_tau >= 0, 0 at x_b exactly for b in tau. Forms: al_tau(w) - e(r tau) t, with e(i) = eps^i for i < D and e(D) = 0 (one small number eps for all e_i), Pi = s - t, bottom t.
(corner) Let g be a flag and sg a face that is not in g. Let j be the least index with c_j not in sg, and b_i in c_i, not in c_(i-1), with b_j not in sg. By `tri` the vector w = sum lam_i x_(b_i), lam_i >= kap eps^i, solves al_(c_i)(w) = e(i+1), s(w) = 1. Then al_sg(w) >= kap eps^j al_sg(x_(b_j)), and r(sg) >= j+1 because c_(j-1) is a proper part of sg. So e(r sg) <= eps^(j+1) < al_sg(w) for small eps. The solution w is unique (`inj`: the D+1 forms are independent, triangular at b_0, .., b_D), so it does not depend on sg. (chain) If two forms sg, tau are 0 at a point with t > 0 and none of the faces contains the other, let rho be their intersection. al_rho <= C (al_sg + al_tau) on the cone (compare at the vertices), so e(r rho) t <= C (e(r sg) + e(r tau)) t <= 2 C eps e(r rho) t: false. If rho is empty the same with s in the place of al_rho. (generation) An extreme ray y with t > 0 has at least D + 1 zero forms (`moreB`). They form a chain and perhaps Pi, so they are a complete flag and Pi, and y is a multiple of the corner. If t = 0, y is a sum of bottom vertices. (fk) If all forms of the faces at b are 0 at (w,t), then for each flag g with b in c_0 w = t w_g + a x_b. Two such flags give t = 0.

Notes on the statements. No cited theorem.

=== STATEMENTS
* real : The truncated prism over a D-polytope, D >= 1: for all small eps the forms and the corners (one for each complete flag) have the table `Rlz` (`Gm.real`).
* steps : Vertices on the steps of a flag, off a given face where this is possible
* inj : The forms of a flag are independent
* corner1 : The corner of a flag, one face at a time
* cmp : Comparison of two forms on the cone
* chain : Two forms that are 0 at one point with t > 0 belong to faces of a chain
-/

/-! # Facet every dimension: prism geo

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Dm.Prm

open PT4Fin (Eh)

variable {D : ℕ}

/-- the first D + 1 coordinates -/
def pr (y : Fin (D + 2) → ℝ) : Eh D := (y 0, fun k => y k.castSucc.succ)

/-- the last coordinate -/
def tt (y : Fin (D + 2) → ℝ) : ℝ := y (Fin.last (D + 1))

/-- the form Df(w) + a t -/
def nv (Df : Dual ℝ (Eh D)) (a : ℝ) : Fin (D + 2) → ℝ := em (Df (1, 0), fun k => Df (0, Pi.single k 1)) a

theorem pr_em (w : Eh D) (t : ℝ) : pr (em w t) = w := by
  refine Prod.ext rfl (funext fun k => ?_)
  simp [pr, em]

theorem tt_em (w : Eh D) (t : ℝ) : tt (em w t) = t := by
  simp only [tt, em, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

theorem pr_smul (c : ℝ) (y : Fin (D + 2) → ℝ) : pr (c • y) = c • pr y := rfl

theorem pr_add (y z : Fin (D + 2) → ℝ) : pr (y + z) = pr y + pr z := rfl

theorem tt_smul (c : ℝ) (y : Fin (D + 2) → ℝ) : tt (c • y) = c * tt y := rfl

theorem tt_add (y z : Fin (D + 2) → ℝ) : tt (y + z) = tt y + tt z := rfl

theorem pr_zero : pr (0 : Fin (D + 2) → ℝ) = 0 := rfl

theorem pr_ext {y z : Fin (D + 2) → ℝ} (h : pr y = pr z) (h4 : tt y = tt z) : y = z := by
  funext i
  refine Fin.cases (congrArg Prod.fst h) (fun i => ?_) i
  refine Fin.lastCases ?_ (fun k => congrFun (congrArg Prod.snd h) k) i
  rw [Fin.succ_last]; exact h4

theorem pr_sum {ι : Type} (s : Finset ι) (g : ι → Fin (D + 2) → ℝ) : pr (∑ i ∈ s, g i) = ∑ i ∈ s, pr (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, pr_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, pr_add, ih]

theorem nv_dot (Df : Dual ℝ (Eh D)) (a : ℝ) (y : Fin (D + 2) → ℝ) : nv Df a ⬝ᵥ y = Df (pr y) + a * tt y := by
  have e : pr y = y 0 • ((1, 0) : Eh D) + ∑ k : Fin D, y k.castSucc.succ • ((0, Pi.single k 1) : Eh D) := by
    refine Prod.ext (by simp [pr, Prod.fst_sum]) (funext fun j => ?_)
    simp [pr, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  have tl : tt y = y (Fin.last D).succ := rfl
  rw [e, map_add, map_smul, map_sum, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_castSucc, tl]
  simp only [map_smul, smul_eq_mul, nv, em, Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last]
  have q : ∑ k : Fin D, Df (0, Pi.single k 1) * y k.castSucc.succ = ∑ k : Fin D, y k.castSucc.succ * Df (0, Pi.single k 1) := Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [q]; ring

theorem pht_dot (y : Fin (D + 2) → ℝ) : pht D ⬝ᵥ y = tt y := by simp [pht, tt]

theorem sht_dot (y : Fin (D + 2) → ℝ) : sht D ⬝ᵥ y = (pr y).1 := by simp [sht, pr]

/-! ## 2. The small numbers -/
/-- e(i) = eps^i for i < D, 0 for i >= D -/
noncomputable def ee (D : ℕ) (ε : ℝ) (i : ℕ) : ℝ := if i < D then ε ^ i else 0

theorem ee_nn {ε : ℝ} (h : 0 < ε) (i) : 0 ≤ ee D ε i := by unfold ee; split_ifs; exacts [by positivity, le_rfl]

theorem ee_pos {ε : ℝ} (h : 0 < ε) {i} (hi : i < D) : 0 < ee D ε i := by unfold ee; rw [ite_eq_left hi]; positivity

theorem ee_le {ε : ℝ} (h : 0 < ε) (h1 : ε < 1) {i j : ℕ} (hij : i < j) : ee D ε j ≤ ε * ee D ε i := by
  by_cases hj : j < D
  · unfold ee; rw [ite_eq_left hj, ite_eq_left (hij.trans hj), ← pow_succ']; exact pow_le_pow_of_le_one h.le h1.le hij
  · have : ee D ε j = 0 := by unfold ee; exact ite_eq_right hj
    rw [this]; exact mul_nonneg h.le (ee_nn h i)

/-! ## 3. The hypotheses -/
/-- the faces with their ranks and the complete flags -/
structure Pos {V T G : Type} (D : ℕ) (st : T → Set V) (r : T → ℕ) (c : G → ℕ → T) : Prop where
  r1 : ∀ τ, 1 ≤ r τ ∧ r τ ≤ D
  rl : ∀ σ τ, st σ ⊆ st τ → r σ ≤ r τ ∧ (r σ = r τ → σ = τ)
  ne : ∀ τ, (st τ).Nonempty
  nu : ∀ τ, ∃ b, b ∉ st τ
  int : ∀ σ τ, (st σ ∩ st τ).Nonempty → ∃ ρ, st ρ = st σ ∩ st τ
  cr : ∀ g i, i < D → r (c g i) = i + 1
  cm : ∀ g i j, i ≤ j → j < D → st (c g i) ⊆ st (c g j)
  full : ∀ d : ℕ → T, (∀ i, i < D → r (d i) = i + 1) → (∀ i j, i ≤ j → j < D → st (d i) ⊆ st (d j)) → ∃ g, ∀ i, i < D → c g i = d i
  two : ∀ b, ∃ g g' i, i < D ∧ c g i ≠ c g' i ∧ b ∈ st (c g 0) ∧ b ∈ st (c g' 0)

/-- vectors and forms with the table of the faces -/
structure Gm {V T : Type} [Fintype V] (st : T → Set V) (x : V → Eh D) (al : T → Dual ℝ (Eh D)) : Prop where
  one : ∀ b, (x b).1 = 1
  nn : ∀ τ b, 0 ≤ al τ (x b) ∧ (al τ (x b) = 0 ↔ b ∈ st τ)
  gen : ∀ y, (∀ τ, 0 ≤ al τ y) → ∃ c : V → ℝ, (∀ b, 0 ≤ c b) ∧ y = ∑ b, c b • x b
  sp : ∀ Df : Dual ℝ (Eh D), (∀ b, Df (x b) = 0) → Df = 0

section

variable {V T G : Type} [Fintype V] {st : T → Set V} {r : T → ℕ} {c : G → ℕ → T} {x : V → Eh D} {al : T → Dual ℝ (Eh D)}

/-- the D + 1 forms of a flag -/
def Af (al : T → Dual ℝ (Eh D)) (d : ℕ → T) : ℕ → Dual ℝ (Eh D)
  | 0 => LinearMap.fst ℝ ℝ (Fin D → ℝ)
  | i + 1 => al (d i)

omit [Fintype V] in
/-- vertices on the steps of a flag, off a given face where this is possible -/
theorem Pos.steps (P : Pos D st r c) (g : G) (σ : Set V) (hu : ∃ b : V, ∀ i, i < D → b ∉ st (c g i)) : ∃ b : ℕ → V, (∀ j, j < D → b j ∈ st (c g j)) ∧ (∀ j i, i < j → i < D → b j ∉ st (c g i)) ∧
    ∀ j, j < D → ¬ st (c g j) ⊆ σ → (∀ i, i < j → st (c g i) ⊆ σ) → b j ∉ σ := by
  obtain ⟨b0, hb0⟩ := hu
  have : ∀ j, ∃ b, (j < D → b ∈ st (c g j)) ∧ (∀ i, i < j → i < D → b ∉ st (c g i)) ∧ (j < D → ¬ st (c g j) ⊆ σ → (∀ i, i < j → st (c g i) ⊆ σ) → b ∉ σ) := fun j => by
    by_cases hj : j < D
    · by_cases k : ¬ st (c g j) ⊆ σ ∧ ∀ i, i < j → st (c g i) ⊆ σ
      · obtain ⟨b, b1, b2⟩ := Set.not_subset.1 k.1
        exact ⟨b, fun _ => b1, fun i hi _ q => b2 (k.2 i hi q), fun _ _ _ => b2⟩
      · rcases j with _ | j
        · obtain ⟨b, hb⟩ := P.ne (c g 0)
          exact ⟨b, fun _ => hb, fun i hi => absurd hi (Nat.not_lt_zero i), fun _ a b => absurd ⟨a, b⟩ k⟩
        · have : ¬ st (c g (j + 1)) ⊆ st (c g j) := fun q => by
            have := (P.rl _ _ q).1; rw [P.cr g _ hj, P.cr g _ (by omega)] at this; omega
          obtain ⟨b, b1, b2⟩ := Set.not_subset.1 this
          exact ⟨b, fun _ => b1, fun i hi _ q => b2 (P.cm g i j (by omega) (by omega) q), fun _ a b => absurd ⟨a, b⟩ k⟩
    · exact ⟨b0, fun q => absurd q hj, fun i _ hi => hb0 i hi, fun q => absurd q hj⟩
  choose b b1 b2 b3 using this
  exact ⟨b, b1, b2, b3⟩

omit [Fintype V] in
theorem Pos.out (P : Pos D st r c) (hD : 0 < D) (g : G) : ∃ b : V, ∀ i, i < D → b ∉ st (c g i) := by
  obtain ⟨b, hb⟩ := P.nu (c g (D - 1))
  exact ⟨b, fun i hi q => hb (P.cm g i (D - 1) (by omega) (by omega) q)⟩

/-- the forms of a flag are independent -/
theorem Gm.inj (M : Gm st x al) (P : Pos D st r c) (hD : 0 < D) (g : G) {w : Eh D} (h1 : w.1 = 0) (h2 : ∀ i, i < D → al (c g i) w = 0) : w = 0 := by
  obtain ⟨b, b1, b2, -⟩ := P.steps g ∅ (P.out hD g)
  have z : ∀ i j, j < i → i ≤ D → Af al (c g) i (x (b j)) = 0 := fun i j hij hi => by
    rcases i with _ | i
    · omega
    · exact (M.nn _ _).2.2 (P.cm g j i (by omega) (by omega) (b1 j (by omega)))
  have p : ∀ i, i ≤ D → Af al (c g) i (x (b i)) ≠ 0 := fun i hi => by
    rcases i with _ | i
    · show (x (b 0)).1 ≠ 0; rw [M.one]; exact one_ne_zero
    · exact fun q => b2 (i + 1) i (Nat.lt_succ_self i) (by omega) ((M.nn _ _).2.1 q)
  have li : LinearIndependent ℝ fun i : Fin (D + 1) => Af al (c g) i := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have key : ∀ n : ℕ, ∀ i : Fin (D + 1), i.1 = n → a i = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
      intro i hi
      have := LinearMap.congr_fun ha (x (b i.1))
      rw [LinearMap.sum_apply, Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)] at this
      · exact (mul_eq_zero.1 this).resolve_right (p i.1 (by omega))
      · rcases lt_or_gt_of_ne (fun q => hk (Fin.ext q) : k.1 ≠ i.1) with q | q
        · rw [ih k.1 (by omega) k rfl]; simp
        · rw [LinearMap.smul_apply, z k.1 i.1 q (by omega), smul_zero]
    exact fun i => key i.1 i rfl
  have sp := li.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, Subspace.dual_finrank_eq, PT4Fin.finrank_Eh])
  refine (Module.forall_dual_apply_eq_zero_iff ℝ w).1 fun f => ?_
  have hf : f ∈ Submodule.span ℝ (Set.range fun i : Fin (D + 1) => Af al (c g) i) := by rw [sp]; trivial
  have le : Submodule.span ℝ (Set.range fun i : Fin (D + 1) => Af al (c g) i) ≤ LinearMap.ker (Module.Dual.eval ℝ (Eh D) w) := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    show Af al (c g) i w = 0
    obtain ⟨i, hi⟩ := i
    rcases i with _ | i
    exacts [h1, h2 i (by omega)])
  exact le hf

/-- the corner of a flag, one face at a time -/
theorem Gm.corner1 (M : Gm st x al) (P : Pos D st r c) (hD : 0 < D) (g : G) (σ : T) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ w : Eh D, w.1 = 1 ∧ (∀ i, i < D → al (c g i) w = ee D ε (i + 1)) ∧
    ((∀ i, i < D → c g i ≠ σ) → ee D ε (r σ) < al σ w) := by
  obtain ⟨b, b1, b2, b3⟩ := P.steps g (st σ) (P.out hD g)
  obtain ⟨κ, K, κ0, ev⟩ := tri D (fun j => x (b j)) (Af al (c g)) (fun i j hij hi => by
      rcases i with _ | i
      · omega
      · exact (M.nn _ _).2.2 (P.cm g j i (by omega) (by omega) (b1 j (by omega)))) (fun i hi => by
      rcases i with _ | i
      · show 0 < (x (b 0)).1; rw [M.one]; exact one_pos
      · exact lt_of_le_of_ne (M.nn _ _).1 fun q => b2 (i + 1) i (Nat.lt_succ_self i) (by omega) ((M.nn _ _).2.1 q.symm)) (fun i j _ _ => by
      rcases i with _ | i
      · show 0 ≤ (x (b j)).1; rw [M.one]; exact zero_le_one
      · exact (M.nn _ _).1)
  have s1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 := (eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds
  by_cases hσ : ∀ i, i < D → c g i ≠ σ
  · classical
    have ex : ∃ j, j < D ∧ ¬ st (c g j) ⊆ st σ := by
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
    have pj : 0 < al σ (x (b j)) := lt_of_le_of_ne (M.nn _ _).1 fun q => b3 j hj hj1 hm ((M.nn _ _).2.1 q.symm)
    have rj : j < r σ := by
      rcases j with _ | j
      · exact (P.r1 σ).1
      · have h1 := P.rl _ _ (hm j (Nat.lt_succ_self j))
        rw [P.cr g j (by omega)] at h1
        exact lt_of_le_of_ne h1.1 fun q => hσ j (by omega) (h1.2 q)
    have s2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < κ * al σ (x (b j)) := (eventually_lt_nhds (by positivity)).filter_mono nhdsWithin_le_nhds
    filter_upwards [ev, s1, s2, self_mem_nhdsWithin] with ε ⟨l, l1, l2⟩ e1 e2 e0
    have e0' : 0 < ε := e0
    refine ⟨_, by have := l2 0 (Nat.zero_le _); rwa [ite_eq_left hD, pow_zero] at this, fun i hi => l2 (i + 1) (by omega), fun _ => ?_⟩
    have ln : ∀ i, i < D → 0 ≤ l i := fun i hi => (by positivity : (0:ℝ) ≤ κ * ε ^ i).trans (l1 i hi).1
    have q1 : l j * al σ (x (b j)) ≤ al σ (∑ i ∈ Finset.range D, l i • x (b i)) := by
      rw [map_sum]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => al σ (l i • x (b i))) (fun i hi => ?_) (Finset.mem_range.2 hj))
      · show _ = al σ (l j • x (b j)); rw [map_smul, smul_eq_mul]
      · show 0 ≤ al σ (l i • x (b i))
        rw [map_smul, smul_eq_mul]; exact mul_nonneg (ln i (Finset.mem_range.1 hi)) (M.nn _ _).1
    refine lt_of_lt_of_le ?_ q1
    have q2 := ee_le (D := D) e0' e1 rj
    have q3 : ee D ε j = ε ^ j := ite_eq_left hj
    rw [q3] at q2
    have q4 : 0 < ε ^ j := by positivity
    have q5 := mul_le_mul_of_nonneg_right (l1 j hj).1 pj.le
    have q6 := mul_lt_mul_of_pos_right e2 q4
    nlinarith
  · filter_upwards [ev] with ε ⟨l, _, l2⟩
    exact ⟨_, by have := l2 0 (Nat.zero_le _); rwa [ite_eq_left hD, pow_zero] at this, fun i hi => l2 (i + 1) (by omega), fun q => absurd q hσ⟩

theorem Gm.corner [Finite T] [Finite G] (M : Gm st x al) (P : Pos D st r c) (hD : 0 < D) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ g : G, ∃ w : Eh D, w.1 = 1 ∧ (∀ i, i < D → al (c g i) w = ee D ε (i + 1)) ∧
    ∀ σ, (∀ i, i < D → c g i ≠ σ) → ee D ε (r σ) < al σ w := by
  have ev := eventually_all.2 fun p : G × T => M.corner1 P hD p.1 p.2
  filter_upwards [ev] with ε h g
  choose w w1 w2 w3 using fun σ => h (g, σ)
  refine ⟨w (c g 0), w1 _, w2 _, fun σ hσ => ?_⟩
  have : w (c g 0) - w σ = 0 := M.inj P hD g (by rw [Prod.fst_sub, w1, w1, sub_self]) fun i hi => by rw [map_sub, w2 _ i hi, w2 _ i hi, sub_self]
  rw [sub_eq_zero.1 this]; exact w3 σ hσ

/-- comparison of two forms on the cone -/
theorem Gm.cmp (M : Gm st x al) (f h : Dual ℝ (Eh D)) (h0 : ∀ b, 0 ≤ h (x b)) (hf : ∀ b, h (x b) = 0 → f (x b) ≤ 0) : ∃ C : ℝ, 0 < C ∧ ∀ y, (∀ τ, 0 ≤ al τ y) → f y ≤ C * h y := by
  have : ∀ b, ∃ C : ℝ, 0 ≤ C ∧ f (x b) ≤ C * h (x b) := fun b => by
    rcases (h0 b).eq_or_lt with q | q
    · exact ⟨0, le_rfl, by rw [zero_mul]; exact hf b q.symm⟩
    · exact ⟨abs (f (x b)) / h (x b), by positivity, by rw [div_mul_cancel₀ _ q.ne']; exact le_abs_self _⟩
  choose C C0 hC using this
  have S0 : 0 ≤ ∑ b, C b := Finset.sum_nonneg fun b _ => C0 b
  refine ⟨1 + ∑ b, C b, by linarith, fun y hy => ?_⟩
  obtain ⟨a, a0, rfl⟩ := M.gen y hy
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have k1 : C b ≤ 1 + ∑ b, C b := by linarith [Finset.single_le_sum (fun b _ => C0 b) (Finset.mem_univ b)]
  have k2 := (hC b).trans (mul_le_mul_of_nonneg_right k1 (h0 b))
  have := mul_le_mul_of_nonneg_left k2 (a0 b)
  linarith

/-- two forms that are 0 at one point with t > 0 belong to faces of a chain -/
theorem Gm.chain [Finite T] (M : Gm st x al) (P : Pos D st r c) (hD : 0 < D) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ σ τ : T, ∀ (w : Eh D) (t : ℝ), 0 < t → t ≤ w.1 → (∀ ρ, ee D ε (r ρ) * t ≤ al ρ w) →
    al σ w = ee D ε (r σ) * t → al τ w = ee D ε (r τ) * t → st σ ⊆ st τ ∨ st τ ⊆ st σ := by
  have key : ∀ p : T × T, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (w : Eh D) (t : ℝ), 0 < t → t ≤ w.1 → (∀ ρ, ee D ε (r ρ) * t ≤ al ρ w) →
      al p.1 w = ee D ε (r p.1) * t → al p.2 w = ee D ε (r p.2) * t → st p.1 ⊆ st p.2 ∨ st p.2 ⊆ st p.1 := by
    rintro ⟨σ, τ⟩
    by_cases hc : st σ ⊆ st τ ∨ st τ ⊆ st σ
    · exact Eventually.of_forall fun ε w t _ _ _ _ _ => hc
    push Not at hc
    -- a form f with the bound e(i), i less than both ranks
    obtain ⟨f, i, i1, i2, i3, hf, fz⟩ : ∃ (f : Dual ℝ (Eh D)) (i : ℕ), i < r σ ∧ i < r τ ∧ i < D ∧ (∀ (ε : ℝ) (w : Eh D) (t : ℝ), t ≤ w.1 → (∀ ρ, ee D ε (r ρ) * t ≤ al ρ w) → ee D ε i * t ≤ f w) ∧
        ∀ b, b ∈ st σ → b ∈ st τ → f (x b) ≤ 0 := by
      by_cases hi : (st σ ∩ st τ).Nonempty
      · obtain ⟨ρ, hρ⟩ := P.int σ τ hi
        have a1 := P.rl ρ σ (by rw [hρ]; exact Set.inter_subset_left)
        have a2 := P.rl ρ τ (by rw [hρ]; exact Set.inter_subset_right)
        have b1 : r ρ < r σ := lt_of_le_of_ne a1.1 fun q => hc.1 (by rw [← a1.2 q, hρ]; exact Set.inter_subset_right)
        have b2 : r ρ < r τ := lt_of_le_of_ne a2.1 fun q => hc.2 (by rw [← a2.2 q, hρ]; exact Set.inter_subset_left)
        exact ⟨al ρ, r ρ, b1, b2, by have := (P.r1 σ).2; omega, fun ε w t _ h => h ρ, fun b h1 h2 => ((M.nn ρ b).2.2 (by rw [hρ]; exact ⟨h1, h2⟩)).le⟩
      · refine ⟨LinearMap.fst ℝ ℝ (Fin D → ℝ), 0, (P.r1 σ).1, (P.r1 τ).1, hD, fun ε w t h _ => ?_, fun b h1 h2 => absurd ⟨b, h1, h2⟩ hi⟩
        have : ee D ε 0 = 1 := by unfold ee; rw [ite_eq_left hD, pow_zero]
        rw [this, one_mul]; exact h
    obtain ⟨C, C0, hC⟩ := M.cmp f (al σ + al τ) (fun b => add_nonneg (M.nn _ _).1 (M.nn _ _).1) fun b hb => by
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (M.nn σ b).1 (M.nn τ b).1).1 hb
      exact fz b ((M.nn _ _).2.1 h1) ((M.nn _ _).2.1 h2)
    have s1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 := (eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds
    have s2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 / (2 * C) := (eventually_lt_nhds (by positivity)).filter_mono nhdsWithin_le_nhds
    filter_upwards [s1, s2, self_mem_nhdsWithin] with ε e1 e2 e0 w t t0 tw h h1 h2
    exfalso
    have e0' : 0 < ε := e0
    have p0 := ee_pos (D := D) e0' i3
    have q1 := hf ε w t tw h
    have q2 := hC w fun ρ => (mul_nonneg (ee_nn e0' _) t0.le).trans (h ρ)
    rw [LinearMap.add_apply, h1, h2] at q2
    have q3 := ee_le (D := D) e0' e1 i1
    have q4 := ee_le (D := D) e0' e1 i2
    rw [lt_div_iff₀ (by positivity)] at e2
    have q5 : C * (ee D ε (r σ) * t + ee D ε (r τ) * t) ≤ (ε * (2 * C)) * (ee D ε i * t) := by
      have : ee D ε (r σ) * t + ee D ε (r τ) * t ≤ 2 * (ε * ee D ε i) * t := by nlinarith
      calc _ ≤ C * (2 * (ε * ee D ε i) * t) := mul_le_mul_of_nonneg_left this C0.le
        _ = _ := by ring
    have q6 := mul_lt_mul_of_pos_right e2 (mul_pos p0 t0)
    linarith
  filter_upwards [eventually_all.2 key] with ε h σ τ using h (σ, τ)

/-- the forms of the prism -/
noncomputable def Hf (r : T → ℕ) (al : T → Dual ℝ (Eh D)) (ε : ℝ) : T ⊕ Unit → Fin (D + 2) → ℝ
  | .inl τ => nv (al τ) (-ee D ε (r τ))
  | .inr _ => nv (LinearMap.fst ℝ ℝ (Fin D → ℝ)) (-1)

theorem Hf_t (ε : ℝ) (τ : T) (y : Fin (D + 2) → ℝ) : Hf r al ε (.inl τ) ⬝ᵥ y = al τ (pr y) - ee D ε (r τ) * tt y := by rw [Hf, nv_dot]; ring

theorem Hf_p (ε : ℝ) (o) (y : Fin (D + 2) → ℝ) : Hf r al ε (.inr o) ⬝ᵥ y = (pr y).1 - tt y := by rw [Hf, nv_dot]; show (pr y).1 + _ = _; ring

variable [Fintype T] [Fintype G] {L : Type}

/-- LEMMA 1: the table of the truncated prism -/
theorem Gm.real (M : Gm st x al) (P : Pos D st r c) (hD : 0 < D) (C : Comb D G (T ⊕ Unit) L V) (hH : ∀ g (m : Fin (D + 1)), C.Hv g m = if m.1 < D then .inl (c g m.1) else .inr ())
    (hZ : ∀ τ b, C.Zn (.inl τ) b ↔ b ∈ st τ) (hZ' : ∀ o b, ¬ C.Zn (.inr o) b) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ u : G → Fin (D + 2) → ℝ, Rlz C (Hf r al ε) (pht D) (sht D) u fun b => em (x b) 0 := by
  classical
  filter_upwards [M.corner P hD, M.chain P hD, self_mem_nhdsWithin] with ε hw hch e0
  have e0' : 0 < ε := e0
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
  have uk : ∀ g y, (∀ m, Hf r al ε (C.Hv g m) ⬝ᵥ y = 0) → y = tt y • em (w g) 1 := fun g y hy => by
    have a1 : ∀ i, i < D → al (c g i) (pr y) = ee D ε (i + 1) * tt y := fun i hi => by
      obtain ⟨m, hm⟩ := (Hm g (.inl (c g i))).2 ⟨i, hi, rfl⟩
      have := hy m; rw [hm, Hf_t, P.cr g i hi] at this; linarith
    have a2 : (pr y).1 = tt y := by
      obtain ⟨m, hm⟩ := (Hm g (.inr ())).2 trivial
      have := hy m; rw [hm, Hf_p] at this; linarith
    have : pr y - tt y • w g = 0 := M.inj P hD g (by rw [Prod.fst_sub, Prod.smul_fst, w1, a2, smul_eq_mul, mul_one, sub_self]) fun i hi => by
      rw [map_sub, map_smul, a1 i hi, w2 g i hi, smul_eq_mul]; ring
    exact pr_ext (by rw [pr_smul, pr_em]; exact sub_eq_zero.1 this) (by rw [tt_smul, tt_em, mul_one])
  refine ⟨fun g => em (w g) 1, fun n g => ?_, fun g y hy => ⟨tt y, uk g y hy⟩, fun g => by rw [pht_dot, tt_em]; exact one_pos, fun g => by rw [sht_dot, pr_em, w1], fun n b => ?_, fun b => by rw [pht_dot, tt_em],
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
      refine sub_eq_zero.1 (M.inj P hD g (by simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, w1, M.one, smul_eq_mul]; ring) fun i hi => ?_)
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
    have hD' : ∀ w, Df w = y ⬝ᵥ em w 0 := fun w => by
      rw [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp [Df, em, LinearMap.sum_apply]
    have D0 := M.sp Df fun b => by rw [hD']; exact hy b
    have z : ∀ w, y ⬝ᵥ em w 0 = 0 := fun w => by rw [← hD', D0]; rfl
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
      (fun y => ∃ (a : G → ℝ) (d : V → ℝ), (∀ v, 0 ≤ a v) ∧ (∀ b, 0 ≤ d b) ∧ y = ∑ v, a v • em (w v) 1 + ∑ b, d b • em (x b) 0) ?_ ?_ ?_ ?_ y (by rintro (_ | m); exacts [h2, h1 m])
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
        · rw [t0, tt, Finset.sum_apply]; exact (Finset.sum_eq_zero fun b _ => by show tt (d b • em (x b) 0) = 0; rw [tt_smul, tt_em, mul_zero]).symm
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

end PT4.Dm.Prm
