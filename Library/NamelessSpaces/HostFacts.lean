/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.FactB
public import Library.NamelessSpaces.FiveSteps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Nameless spaces: host facts

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PL.N2.Ex

open scoped Classical

namespace Src

variable {r : ℕ} {S : Src r} {N : ℕ} {hN : S.L + 10 ≤ N}

/-! ### 1. Many cells that are valid at all levels: a residue class modulo 3 or 4 -/
/-- in each row the integer columns of one residue class modulo 3 or 4 are in no hole of a frame cap -/
theorem prog_row (ok : CodeOK N S.f (S.C N)) (z : ℤ) : ∃ md c : ℕ, (md = 3 ∨ md = 4) ∧ c < md ∧ ∀ i t : ℕ, i + 6 ≤ N → i % md = c → t = i + S.f → S.C N t = 2 * i → ∀ k : Fr N S.f, ¬ Ng (S.C N) k t z := by
  -- only family B with m = N
  have red : ∀ i t : ℕ, i + 6 ≤ N → S.C N t = 2 * i → ∀ k : Fr N S.f, Ng (S.C N) k t z → 3 ≤ k.ty ∧ k.ty ≤ 5 ∧ 0 ≤ z - N ∧ z - N ≤ 34 ∧ GB k.ty k.nr k.v2 t (2 * i) (z - N) := fun i t hi hc k h => by
    have hp := ng_np k t z h
    rcases fam k with a | a | a
    · obtain ⟨n, r, -⟩ := toA k a t z hp; unfold RA at r; omega
    · obtain ⟨n, r, -, g⟩ := toB ok k a.1 a.2 t z hp
      have g := g h
      have : n = N := by unfold RB at r; omega
      subst this
      rw [hc] at g r
      unfold RB at r
      exact ⟨a.1, a.2, by omega, by omega, g⟩
    · have r := toV k a t z hp; unfold RV at r; omega
  by_cases c1 : 14 ≤ z - N ∧ z - N ≤ 22
  · refine ⟨3, (((z - N - 14) / 3 + 2) % 3).toNat, Or.inl rfl, by omega, fun i t hi hr ht hc k h => ?_⟩
    obtain ⟨h1, h2, h3, h4, g⟩ := red i t hi hc k h
    have s1 := k.v2_le
    generalize k.ty = τ at h1 h2 g; generalize k.nr = κ at g; generalize (k.v2 : ℤ) = s at g s1
    interval_cases τ <;> simp only [GB] at g <;> omega
  · by_cases c2 : 23 ≤ z - N
    · refine ⟨4, (((z - N - 23) / 3 + 2) % 4).toNat, Or.inr rfl, by omega, fun i t hi hr ht hc k h => ?_⟩
      obtain ⟨h1, h2, h3, h4, g⟩ := red i t hi hc k h
      have s1 := k.v2_le
      generalize k.ty = τ at h1 h2 g; generalize k.nr = κ at g; generalize (k.v2 : ℤ) = s at g s1
      interval_cases τ <;> simp only [GB] at g <;> omega
    · refine ⟨4, (((z - N + 1) / 2 + S.f) % 2).toNat, Or.inr rfl, by omega, fun i t hi hr ht hc k h => ?_⟩
      obtain ⟨h1, h2, h3, h4, g⟩ := red i t hi hc k h
      have s1 := k.v2_le
      generalize k.ty = τ at h1 h2 g; generalize k.nr = κ at g; generalize (k.v2 : ℤ) = s at g s1
      interval_cases τ <;> simp only [GB] at g <;> omega

/-- the same for the columns -/
theorem prog_col (ok : CodeOK N S.f (S.C N)) (t : ℕ) (ht : t < N + 101 + S.f) : ∃ md c : ℕ, (md = 3 ∨ md = 4) ∧ c < md ∧ ∀ z : ℕ, z + 6 ≤ N → z % md = c → ∀ k : Fr N S.f, ¬ Ng (S.C N) k t z := by
  have red : ∀ z : ℕ, z + 6 ≤ N → ∀ k : Fr N S.f, Ng (S.C N) k t z → k.ty ≤ 2 ∧ 0 ≤ S.C N t - 2 * N ∧ S.C N t - 2 * N ≤ 69 ∧ S.C N t % 2 = 0 ∧ GA k.ty k.nr k.v2 (S.C N t - 2 * N) z := fun z hz k h => by
    have hp := ng_np k t z h
    rcases fam k with a | a | a
    · obtain ⟨n, r, -, g⟩ := toA k a t z hp
      have g := g h
      have e := even_of (ok.c t ht).2 r
      have : n = N := by unfold RA at r; omega
      subst this
      unfold RA at r
      exact ⟨a, by omega, by omega, e, g⟩
    · obtain ⟨n, r, -⟩ := toB ok k a.1 a.2 t z hp; unfold RB at r; omega
    · have r := toV k a t z hp; unfold RV at r; omega
  set u := S.C N t - 2 * N with hu
  by_cases c1 : 28 ≤ u ∧ u ≤ 45
  · refine ⟨3, (((u / 2 - 14) / 3 + 2) % 3).toNat, Or.inl rfl, by omega, fun z hz hr k h => ?_⟩
    obtain ⟨h1, h2, h3, h4, g⟩ := red z hz k h
    have s1 := k.v2_le
    generalize k.ty = τ at h1 g; generalize k.nr = κ at g; generalize (k.v2 : ℤ) = s at g s1
    interval_cases τ <;> simp only [GA] at g <;> omega
  · by_cases c2 : 46 ≤ u
    · refine ⟨4, (((u / 2 - 23) / 3 + 2) % 4).toNat, Or.inr rfl, by omega, fun z hz hr k h => ?_⟩
      obtain ⟨h1, h2, h3, h4, g⟩ := red z hz k h
      have s1 := k.v2_le
      generalize k.ty = τ at h1 g; generalize k.nr = κ at g; generalize (k.v2 : ℤ) = s at g s1
      interval_cases τ <;> simp only [GA] at g <;> omega
    · refine ⟨4, (((u / 2 + 1) / 2) % 2).toNat, Or.inr rfl, by omega, fun z hz hr k h => ?_⟩
      obtain ⟨h1, h2, h3, h4, g⟩ := red z hz k h
      have s1 := k.v2_le
      generalize k.ty = τ at h1 g; generalize k.nr = κ at g; generalize (k.v2 : ℤ) = s at g s1
      interval_cases τ <;> simp only [GA] at g <;> omega

theorem prog_card {β : Type} {L md c : ℕ} (hmd : md = 3 ∨ md = 4) (hc : c < md) (g : ℕ → β) (P : Finset β) (inj : ∀ i j, i + 6 ≤ N → j + 6 ≤ N → L < i → L < j → g i = g j → i = j) (h : ∀ i, L < i → i + 6 ≤ N → i % md = c → g i ∈ P) : N ≤ 4 * (P.card + (L + 10)) := by
  have key : (Finset.range (N / 4 - (L + 9))).card ≤ P.card := by
    refine Finset.card_le_card_of_injOn (fun k => g (md * (L + 1 + k) + c)) (fun k hk => ?_) fun k hk k' hk' e => ?_
    · have := Finset.mem_range.1 hk
      refine h _ ?_ ?_ ?_
      · rcases hmd with rfl | rfl <;> omega
      · rcases hmd with rfl | rfl <;> omega
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    · have a := Finset.mem_range.1 (Finset.mem_coe.1 hk)
      have a' := Finset.mem_range.1 (Finset.mem_coe.1 hk')
      have := inj _ _ (by rcases hmd with rfl | rfl <;> omega) (by rcases hmd with rfl | rfl <;> omega) (by rcases hmd with rfl | rfl <;> omega) (by rcases hmd with rfl | rfl <;> omega) e
      rcases hmd with rfl | rfl <;> omega
  rw [Finset.card_range] at key
  omega

/-- (b), the rows -/
theorem f_row (z : Fin (S.host N hN).nB) : N ≤ 4 * ((Finset.univ.filter fun x => ∀ J, (S.host N hN).valid x z J).card + (S.L + 10)) := by
  have ok := S.ok N hN
  obtain ⟨md, c, h1, h2, h3⟩ := prog_row (S := S) ok z.val
  have ex : ∀ i : ℕ, ∃ t : Fin (S.host N hN).nA, S.L < i → i + 6 ≤ N → t.val = i + S.f ∧ S.xs N t = i := fun i => by
    by_cases q : S.L < i ∧ i + 6 ≤ N
    · obtain ⟨t, ht⟩ := idx (S := S) (N := N) q.1.le (by omega) hN; exact ⟨t, fun _ _ => ht⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ q⟩
  choose g hg using ex
  refine prog_card h1 h2 g _ (fun i j hi hj li lj e => ?_) fun i li hi hm => ?_
  · have a := (hg i li hi).1
    have b := (hg j lj hj).1
    rw [e] at a; omega
  · obtain ⟨a, b⟩ := hg i li hi
    have cd := code_int (g i) i (by rw [b]; push_cast; rfl)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, good (h3 i _ hi hm a cd) (Or.inl (by omega))⟩

/-- (b), the columns -/
theorem f_col (x : Fin (S.host N hN).nA) : N ≤ 4 * ((Finset.univ.filter fun z => ∀ J, (S.host N hN).valid x z J).card + (S.L + 10)) := by
  have ok := S.ok N hN
  obtain ⟨md, c, h1, h2, h3⟩ := prog_col (S := S) ok x.val x.2
  refine prog_card h1 h2 (fun i => (if h : i < (S.host N hN).nB then ⟨i, h⟩ else 0 : Fin (S.host N hN).nB)) _ (fun i j hi hj li lj e => ?_) fun i li hi hm => ?_
  · rw [dif_pos (by show i < N + 101; omega), dif_pos (by show j < N + 101; omega)] at e
    exact congrArg Fin.val e
  · rw [dif_pos (by show i < N + 101; omega)]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, good (h3 i hi hm) (Or.inr li)⟩

/-! ### 2. Empty cells -/
theorem af_a (x : Fin (S.host N hN).nA) (z : Fin (S.host N hN).nB) (z0 : Fin (N + 99)) (h1 : z.val = z0.val + 1) (h2 : S.xs N x = ((nn N (z0 + 1) + 1 + 4 * ((0 : Fin 3) : ℕ) + 2 * ((z0 + 1) % 2) : ℤ) : ℝ)) : (S.host N hN).emp x z := by
  refine emp_of (k := .inr (.a z0 0)) ?_
  show cD _ _ _ < 0
  rw [cell_eq', S.xe_val N x, h2]
  unfold cD
  rw [qd_apply, show ((z.val : ℤ) : ℝ) = (((z0 : ℕ) + 1 : ℤ) : ℝ) by rw [h1]; push_cast; rfl]
  norm_num

theorem af_d (x : Fin (S.host N hN).nA) (z : Fin (S.host N hN).nB) (t0 : Fin (N + 99 + S.f)) (h1 : x.val = t0.val + 1) (h2 : (z.val : ℤ) = mm N (S.C N (t0 + 1)) + 1 + 4 * ((0 : Fin 3) : ℕ) + 2 * ((t0 + 1) % 2)) : (S.host N hN).emp x z := by
  refine emp_of (k := .inr (.d t0 0)) ?_
  show cE _ _ _ _ _ < 0
  have := t0.2
  rw [cell_eq', h1]
  exact (sE (xe_lt (by omega) (by omega)) (xe_lt (by omega) (by omega)) _ _ (Or.inr (Or.inl rfl))).2.2 (Or.inl h2)

theorem f_c2A (x : Fin (S.host N hN).nA) (h0 : x ≠ 0) (h1 : x + 1 ≠ 0) : ∃ z, (S.host N hN).emp x z := by
  have a : x.val ≠ 0 := fun q => h0 (Fin.ext (by rw [q]; simp))
  have b := succA x h1
  have b' : (x + 1).val < N + 101 + S.f := (x + 1).2
  have m := mm_cases N (S.C N (x.val - 1 + 1))
  let zz : ℤ := mm N (S.C N (x.val - 1 + 1)) + 1 + 4 * ((0 : Fin 3) : ℕ) + 2 * (((x.val - 1 : ℕ) + 1 : ℤ) % 2)
  have hz : 0 ≤ zz ∧ zz < N + 101 := by have : ((0 : Fin 3) : ℕ) = 0 := rfl; simp only [zz]; omega
  refine ⟨⟨zz.toNat, by show _ < N + 101; omega⟩, af_d x _ ⟨x.val - 1, by omega⟩ (by show _ = x.val - 1 + 1; omega) ?_⟩
  show ((zz.toNat : ℕ) : ℤ) = zz
  omega

theorem f_c2B (z : Fin (S.host N hN).nB) (h0 : z ≠ 0) (h1 : z + 1 ≠ 0) : ∃ x, (S.host N hN).emp x z := by
  have a : z.val ≠ 0 := fun q => h0 (Fin.ext (by rw [q]; simp))
  have b := succB z h1
  have b' : (z + 1).val < N + 101 := (z + 1).2
  have m := nn_cases N ((z.val - 1 : ℕ) + 1)
  let xx : ℤ := nn N ((z.val - 1 : ℕ) + 1) + 1 + 4 * ((0 : Fin 3) : ℕ) + 2 * (((z.val - 1 : ℕ) + 1 : ℤ) % 2)
  have hz : 0 ≤ xx ∧ xx < N + 101 := by have : ((0 : Fin 3) : ℕ) = 0 := rfl; simp only [xx]; omega
  obtain ⟨x, hx⟩ := (S.rng N ((xx.toNat : ℕ) : ℝ)).2 (Or.inl ⟨xx.toNat, by omega, rfl⟩)
  refine ⟨x, af_a x z ⟨z.val - 1, by omega⟩ (by show _ = z.val - 1 + 1; omega) ?_⟩
  rw [hx]
  have : ((xx.toNat : ℤ) : ℝ) = ((xx : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg hz.1]
  exact_mod_cast this

theorem f_c3A (x : Fin (S.host N hN).nA) (h : S.xs N x = N + 1) : N ≤ 2 * ((Finset.univ.filter fun z => (S.host N hN).emp x z).card + 1) := by
  have key : (Finset.range (N / 2)).card ≤ (Finset.univ.filter fun z => (S.host N hN).emp x z).card := by
    refine Finset.card_le_card_of_injOn (fun k => (if h : 2 * k + 2 < N + 101 then ⟨2 * k + 2, h⟩ else 0 : Fin (S.host N hN).nB)) (fun k hk => ?_) fun k hk k' hk' e => ?_
    · have := Finset.mem_range.1 hk
      dsimp only; rw [dif_pos (by omega)]
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, af_a x _ ⟨2 * k + 1, by omega⟩ rfl ?_⟩)
      have m := nn_cases N ((2 * k + 1 : ℕ) + 1)
      have : nn N ((2 * k + 1 : ℕ) + 1) + 1 + 4 * (((0 : Fin 3) : ℕ) : ℤ) + 2 * (((2 * k + 1 : ℕ) + 1 : ℤ) % 2) = N + 1 := by have : ((0 : Fin 3) : ℕ) = 0 := rfl; omega
      rw [h]; show (N : ℝ) + 1 = ((nn N ((2 * k + 1 : ℕ) + 1) + 1 + 4 * (((0 : Fin 3) : ℕ) : ℤ) + 2 * (((2 * k + 1 : ℕ) + 1 : ℤ) % 2) : ℤ) : ℝ)
      rw [this]; push_cast; rfl
    · have a := Finset.mem_range.1 (Finset.mem_coe.1 hk)
      have a' := Finset.mem_range.1 (Finset.mem_coe.1 hk')
      dsimp only at e; rw [dif_pos (by omega), dif_pos (by omega)] at e
      have := congrArg Fin.val e
      have : 2 * k + 2 = 2 * k' + 2 := this
      omega
  rw [Finset.card_range] at key; omega

theorem f_c3B (z : Fin (S.host N hN).nB) (h : (S.host N hN).zs z = N + 1) : N ≤ 2 * ((Finset.univ.filter fun x => (S.host N hN).emp x z).card + 3) := by
  have hz : z.val = N + 1 := by have h : (z.val : ℝ) = N + 1 := h; exact_mod_cast h
  have key : (Finset.range ((N - 4) / 2)).card ≤ (Finset.univ.filter fun x => (S.host N hN).emp x z).card := by
    refine Finset.card_le_card_of_injOn (fun k => (if h : 2 * k + 2 < N + 101 + S.f then ⟨2 * k + 2, h⟩ else 0 : Fin (S.host N hN).nA)) (fun k hk => ?_) fun k hk k' hk' e => ?_
    · have := Finset.mem_range.1 hk
      dsimp only; rw [dif_pos (by omega)]
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, af_d _ z ⟨2 * k + 1, by omega⟩ rfl ?_⟩)
      have m := mm_cases N (S.C N (2 * k + 1 + 1))
      have l := le_idx hN ⟨2 * k + 2, by omega⟩
      have l' := (col_L (hN := hN) ⟨2 * k + 2, by show _ < N + 101 + S.f; omega⟩ (2 * k + 2 : ℕ)).1.1 (by push_cast at l ⊢; exact l)
      have l' : S.C N (2 * k + 1 + 1) ≤ 2 * ((2 * k + 2 : ℕ) : ℤ) := l'
      show (z.val : ℤ) = mm N (S.C N (2 * k + 1 + 1)) + 1 + 4 * (((0 : Fin 3) : ℕ) : ℤ) + 2 * (((2 * k + 1 : ℕ) + 1 : ℤ) % 2)
      have : ((0 : Fin 3) : ℕ) = 0 := rfl
      omega
    · have a := Finset.mem_range.1 (Finset.mem_coe.1 hk)
      have a' := Finset.mem_range.1 (Finset.mem_coe.1 hk')
      dsimp only at e; rw [dif_pos (by omega), dif_pos (by omega)] at e
      have := congrArg Fin.val e
      have : 2 * k + 2 = 2 * k' + 2 := this
      omega
  rw [Finset.card_range] at key; omega

/-- the numbers of the columns and rows in an interval -/
theorem colcount (a : ℤ) (m : ℕ) : (Finset.univ.filter fun x : Fin (S.host N hN).nA => 2 * a ≤ S.C N x.val ∧ S.C N x.val ≤ 2 * (a + m)).card ≤ m + 1 + S.f := by
  have : ((Finset.univ.filter fun x : Fin (S.host N hN).nA => 2 * a ≤ S.C N x.val ∧ S.C N x.val ≤ 2 * (a + m)).card) ≤ (((Finset.Icc a (a + m)).image fun k : ℤ => (k : ℝ)) ∪ S.nons).card := by
    refine Finset.card_le_card_of_injOn (fun x => S.xs N x) (fun x hx => ?_) fun x _ y _ e => (S.mono N).injective e
    have hx := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
    rcases (S.rng N _).1 ⟨x, rfl⟩ with ⟨k, hk, h⟩ | ⟨j, h⟩
    · have := code_int (hN := hN) x k (by rw [h]; push_cast; rfl)
      refine Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 (by omega), by show _ = S.xs N x; rw [h]; push_cast; rfl⟩))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, h.symm⟩))
  refine this.trans ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_image_le.trans (by rw [Int.card_Icc]; omega)) (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin]))))

theorem rowcount (a : ℤ) (m : ℕ) : (Finset.univ.filter fun z : Fin (S.host N hN).nB => a ≤ z.val ∧ (z.val : ℤ) ≤ a + m).card ≤ m + 1 := by
  have : (Finset.univ.filter fun z : Fin (S.host N hN).nB => a ≤ z.val ∧ (z.val : ℤ) ≤ a + m).card ≤ (Finset.Icc a (a + m)).card := by
    refine Finset.card_le_card_of_injOn (fun z => (z.val : ℤ)) (fun z hz => ?_) fun x _ y _ e => Fin.ext (Int.ofNat_inj.1 e)
    exact Finset.mem_coe.2 (Finset.mem_Icc.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2)
  refine this.trans (by rw [Int.card_Icc]; omega)

theorem f_c4A (x : Fin (S.host N hN).nA) (h : S.xs N x ≤ 100) (big : 200 ≤ N) : (Finset.univ.filter fun z => (S.host N hN).emp x z).card ≤ S.L + 40 := by
  have hc := (col_L (hN := hN) x 100).1.1 (by push_cast; exact h)
  have ok := S.ok N hN
  have sub : (Finset.univ.filter fun z => (S.host N hN).emp x z) ⊆ (Finset.univ.filter fun z : Fin (S.host N hN).nB => (0 : ℤ) ≤ z.val ∧ (z.val : ℤ) ≤ 0 + S.L) ∪ (Finset.univ.filter fun z : Fin (S.host N hN).nB => (N : ℤ) ≤ z.val ∧ (z.val : ℤ) ≤ N + (34 : ℕ)) := fun z hz => by
    by_contra c
    rw [Finset.mem_union, not_or, Finset.mem_filter, Finset.mem_filter] at c
    have c1 : ¬ ((0 : ℤ) ≤ z.val ∧ (z.val : ℤ) ≤ 0 + S.L) := fun q => c.1 ⟨Finset.mem_univ _, q⟩
    have c2 : ¬ ((N : ℤ) ≤ z.val ∧ (z.val : ℤ) ≤ N + (34 : ℕ)) := fun q => c.2 ⟨Finset.mem_univ _, q⟩
    refine (Finset.mem_filter.1 hz).2 ∅ (good (fun k hk => ?_) (Or.inr (by omega)) ∅)
    rcases regs ok k _ _ (ng_np _ _ _ hk) with ⟨n, r⟩ | ⟨n, r⟩ | r
    · unfold RA at r; omega
    · unfold RB at r; omega
    · unfold RV at r; omega
  have a := rowcount (S := S) (hN := hN) 0 S.L
  have b := rowcount (S := S) (hN := hN) N 34
  have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega

theorem f_c4B (z : Fin (S.host N hN).nB) (h : (S.host N hN).zs z ≤ 100) (big : 200 ≤ N) : (Finset.univ.filter fun x => (S.host N hN).emp x z).card ≤ S.L + 2 * S.f + 40 := by
  have hz : z.val ≤ 100 := by have h : (z.val : ℝ) ≤ 100 := h; exact_mod_cast h
  have ok := S.ok N hN
  have sub : (Finset.univ.filter fun x => (S.host N hN).emp x z) ⊆ (Finset.univ.filter fun x : Fin (S.host N hN).nA => 2 * (0 : ℤ) ≤ S.C N x.val ∧ S.C N x.val ≤ 2 * (0 + S.L)) ∪ (Finset.univ.filter fun x : Fin (S.host N hN).nA => 2 * (N : ℤ) ≤ S.C N x.val ∧ S.C N x.val ≤ 2 * (N + (35 : ℕ))) := fun x hx => by
    by_contra c
    rw [Finset.mem_union, not_or, Finset.mem_filter, Finset.mem_filter] at c
    have c1 : ¬ (2 * (0 : ℤ) ≤ S.C N x.val ∧ S.C N x.val ≤ 2 * (0 + S.L)) := fun q => c.1 ⟨Finset.mem_univ _, q⟩
    have c2 : ¬ (2 * (N : ℤ) ≤ S.C N x.val ∧ S.C N x.val ≤ 2 * (N + (35 : ℕ))) := fun q => c.2 ⟨Finset.mem_univ _, q⟩
    have cc := (ok.c x.val x.2).1
    refine (Finset.mem_filter.1 hx).2 ∅ (good (fun k hk => ?_) (Or.inl (by omega)) ∅)
    rcases regs ok k _ _ (ng_np _ _ _ hk) with ⟨n, r⟩ | ⟨n, r⟩ | r
    · unfold RA at r; omega
    · unfold RB at r; omega
    · unfold RV at r; omega
  have a := colcount (S := S) (hN := hN) 0 S.L
  have b := colcount (S := S) (hN := hN) N 35
  have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega

/-- (c), the first and the last column and row -/
theorem f_c1 (x : Fin (S.host N hN).nA) (z : Fin (S.host N hN).nB) (h : (x = 0 ∨ x + 1 = 0) ∨ (z = 0 ∨ z + 1 = 0)) : ¬ (S.host N hN).emp x z := by
  intro e
  refine e ∅ (valid_iff.2 ⟨fun k => ?_, fun k => ?_⟩)
  · by_contra q
    obtain ⟨⟨a, b⟩, c, d⟩ := bd (not_le.1 q)
    tauto
  · by_contra q
    obtain ⟨a, b⟩ := up_win (not_le.1 q).le
    have h1 := S.hk; have h2 := S.hb; have h3 := S.hL
    have a := abs_le.1 a
    have b := abs_le.1 b
    have k1 : (S.W : ℝ) + 10 < S.k0 := by exact_mod_cast (by simp only [W]; omega : S.W + 10 < S.k0)
    have k2 : (S.W : ℝ) < S.b0 := by exact_mod_cast (by simp only [W]; omega : S.W < S.b0)
    have k3 : (S.k0 : ℝ) + S.W ≤ S.L := by exact_mod_cast h3.1
    have k4 : (S.b0 : ℝ) + S.W ≤ S.L := by exact_mod_cast h3.2
    have k5 : (S.L : ℝ) + 10 ≤ N := by exact_mod_cast hN
    rcases h with (h | h) | (h | h)
    · rw [first x h] at a; linarith
    · rw [last x h] at a; push_cast at *; linarith
    · have : z.val = 0 := by rw [h]; simp
      rw [this] at b; push_cast at *; linarith
    · rw [lastB z h] at b; push_cast at *; linarith

/-! ### 3. (d) -/
/-- each cap that does not depend on `s` is `≤ 0` only in a box of bounded size -/
theorem inbox (k) : ∃ a c : ℤ, ∀ (x : Fin (S.host N hN).nA) (z : Fin (S.host N hN).nB), (S.host N hN).capn k ((S.host N hN).cell x z) ≤ 0 → (2 * a ≤ S.C N x.val ∧ S.C N x.val ≤ 2 * (a + (S.L + 30 : ℕ))) ∧ c ≤ z.val ∧ (z.val : ℤ) ≤ c + (S.L + 30 : ℕ) := by
  have ok := S.ok N hN
  rcases k with k | k
  · refine ⟨0, 0, fun x z h => ?_⟩
    have := ar_low (k := k) h
    omega
  · suffices H : ∃ a c : ℤ, ∀ (t : ℕ) (z : ℤ), Np (S.C N) k t z → (2 * a ≤ S.C N t ∧ S.C N t ≤ 2 * (a + 30)) ∧ c ≤ z ∧ z ≤ c + 30 by
      obtain ⟨a, c, H⟩ := H
      refine ⟨a, c, fun x z h => ?_⟩
      have := H _ _ ((fr_sign k x z).1 h)
      omega
    rcases k with ⟨z0, s⟩ | z0 | z0 | ⟨t0, s⟩ | i0 | i0 | q
    · refine ⟨nn N (z0 + 1) + 1 + 4 * s + 2 * ((z0 + 1) % 2) - 1, z0, fun t z h => ?_⟩
      simp only [Np] at h; omega
    · refine ⟨nn N (z0 + 1) + 15 + 3 * ((z0 + 1) % 3) - 1, z0, fun t z h => ?_⟩
      simp only [Np] at h; omega
    · refine ⟨nn N (z0 + 2) + 24 + 3 * ((z0 + 2) % 4) - 2, z0, fun t z h => ?_⟩
      simp only [Np] at h; omega
    · refine ⟨S.C N t0 / 2, mm N (S.C N (t0 + 1)) + 1 + 4 * s + 2 * ((t0 + 1) % 2) - 1, fun t z h => ?_⟩
      obtain ⟨-, -, F3, F4, F5, F6, F7⟩ := fct ok t (.d t0 s)
      have : (t : ℤ) = t0 ∨ (t : ℤ) = t0 + 1 ∨ (t : ℤ) = t0 + 2 := by simp only [Np] at h; omega
      refine ⟨?_, by simp only [Np] at h; omega⟩
      rcases this with q | q | q
      · rw [F5 q]; omega
      · rw [F6 q]; omega
      · rw [F7 q]; omega
    · refine ⟨i0, mm N (2 * (i0 + 1)) + 15 + 3 * ((i0 + 1) % 3) - 1, fun t z h => ?_⟩
      simp only [Np] at h; omega
    · refine ⟨i0, mm N (2 * (i0 + 2)) + 24 + 3 * ((i0 + 2) % 4) - 1, fun t z h => ?_⟩
      simp only [Np] at h; omega
    · refine ⟨N + 37, N + 37, fun t z h => ?_⟩
      fin_cases q <;> simp only [Np] at h <;> omega

/-- the number of the vertices of `Q'` at which a cap is 0 -/
theorem f_few (k) : {p | p ∈ (S.host N hN).Ex' ∧ (S.host N hN).capn k p = 0}.Finite ∧ {p | p ∈ (S.host N hN).Ex' ∧ (S.host N hN).capn k p = 0}.ncard ≤ 5 * ((S.L + 30 + 1 + S.f) * (S.L + 30 + 1)) := by
  obtain ⟨a, c, h⟩ := inbox (S := S) (hN := hN) k
  refine sep.few k ((Finset.univ.filter fun x : Fin (S.host N hN).nA => 2 * a ≤ S.C N x.val ∧ S.C N x.val ≤ 2 * (a + (S.L + 30 : ℕ))) ×ˢ (Finset.univ.filter fun z : Fin (S.host N hN).nB => c ≤ z.val ∧ (z.val : ℤ) ≤ c + (S.L + 30 : ℕ))) (fun x z q => ?_) ?_
  · obtain ⟨h1, h2⟩ := h x z q
    exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩⟩
  · rw [Finset.card_product]; exact Nat.mul_le_mul (colcount a _) (rowcount c _)

def bU (S : Src r) : ℕ := 2 ^ (2 * (2 * S.W + 1 + S.f)) * (2 ^ (2 * (2 * S.W + 1)) * (2 ^ (2 * r) * 2 ^ (Fintype.card S.KU + 2 * r)))

theorem f_d2 : {q | q ∈ (S.host N hN).Ex ∧ ∃ k, (S.host N hN).capu k q = 0}.Finite ∧ {q | q ∈ (S.host N hN).Ex ∧ ∃ k, (S.host N hN).capu k q = 0}.ncard ≤ bU S := by
  -- the columns and the rows of the window
  let WA := {x : Fin (S.host N hN).nA // |S.xs N x - S.k0| ≤ (S.W : ℝ)}
  let WB := {z : Fin (S.host N hN).nB // |(S.host N hN).zs z - S.b0| ≤ (S.W : ℝ)}
  have k0W : S.W ≤ S.k0 ∧ S.W ≤ S.b0 := by have := S.hk; have := S.hb; simp only [W]; omega
  have cA : Fintype.card WA ≤ 2 * S.W + 1 + S.f := by
    rw [Fintype.card_subtype]
    refine (Finset.card_le_card fun x hx => ?_).trans (colcount (S := S) (hN := hN) (S.k0 - S.W) (2 * S.W))
    have h := abs_le.1 (Finset.mem_filter.1 hx).2
    have a := (col_L (hN := hN) x (S.k0 - S.W)).2.1 (by push_cast at h ⊢; linarith)
    have b := (col_L (hN := hN) x (S.k0 + S.W)).1.1 (by push_cast at h ⊢; linarith)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
  have cB : Fintype.card WB ≤ 2 * S.W + 1 := by
    rw [Fintype.card_subtype]
    refine (Finset.card_le_card fun x hx => ?_).trans (rowcount (S := S) (hN := hN) (S.b0 - S.W) (2 * S.W))
    have h := abs_le.1 (Finset.mem_filter.1 hx).2
    have h1 : (S.b0 : ℝ) - S.W ≤ (x.val : ℝ) := by have : (S.host N hN).zs x = (x.val : ℝ) := rfl; linarith
    have h2 : (x.val : ℝ) ≤ S.b0 + S.W := by have : (S.host N hN).zs x = (x.val : ℝ) := rfl; linarith
    have h1 : ((S.b0 - S.W : ℤ) : ℝ) ≤ ((x.val : ℤ) : ℝ) := by push_cast at h1 ⊢; exact h1
    have h2 : ((x.val : ℤ) : ℝ) ≤ ((S.b0 + S.W : ℤ) : ℝ) := by push_cast at h2 ⊢; exact h2
    have := Int.cast_le.1 h1; have := Int.cast_le.1 h2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
  -- the names of the functions that can vanish
  let nmA : WA × Bool → Fin (S.host N hN).nA := fun c => if c.2 then c.1.1 else c.1.1 - 1
  let nmB : WB × Bool → Fin (S.host N hN).nB := fun c => if c.2 then c.1.1 else c.1.1 - 1
  have key := Host.ncard_le (γ := Finset (WA × Bool) × Finset (WB × Bool) × Finset (Fin r × Bool) × Finset (S.KU ⊕ (Fin r × Bool))) {q | q ∈ (S.host N hN).Ex ∧ ∃ k, (S.host N hN).capu k q = 0}
    (fun q c => c.1 = Finset.univ.filter (fun e => (S.host N hN).fn (.a (nmA e)) q = 0) ∧ c.2.1 = Finset.univ.filter (fun e => (S.host N hN).fn (.b (nmB e)) q = 0) ∧
      c.2.2.1 = Finset.univ.filter (fun e => (S.host N hN).fn (.c e.1 e.2) q = 0) ∧ c.2.2.2 = Finset.univ.filter (fun e => (S.host N hN).capu e q = 0)) (fun q _ => ⟨(_, _, _, _), rfl, rfl, rfl, rfl⟩) (fun q hq q' hq' c h h' => by
      obtain ⟨h1, h2, h3, h4⟩ := h
      obtain ⟨h1', h2', h3', h4'⟩ := h'
      obtain ⟨⟨qQ, ext⟩, k, hk⟩ := And.intro (mem_extremePoints_iff_left.1 hq.1) hq.2
      have q'Q := (mem_extremePoints_iff_left.1 hq'.1).1
      have g1 : q.1.1 ∈ Pg (S.host N hN).xs := fun i => qQ (.a i)
      have g2 : q.1.2 ∈ Pg (S.host N hN).zs := fun i => qQ (.b i)
      have g3 : ∀ i, 0 ≤ q.2 i ∧ q.2 i ≤ 1 := fun i => ⟨qQ (.c i true), sub_nonneg.1 (qQ (.c i false))⟩
      obtain ⟨c1, c2⟩ := chord g1 g2 g3 hk.le
      -- what is 0 at q is 0 at q'
      have zz : ∀ u, (S.host N hN).fn u q = 0 → (S.host N hN).fn u q' = 0 := by
        rintro (i | j | ⟨i, t⟩ | l | l) hu
        · have hu : sd (S.host N hN).xs i q.1.1 = 0 := hu
          have ex : ∃ e, nmA e = i := by
            by_contra no
            push Not at no
            refine absurd hu (posA g1 c1 (sd (S.host N hN).xs i) (fun s t st p p' => sd_comb i st p p') fun x hx => lt_of_le_of_ne (sd_vt_nonneg (S.host N hN).mono Host.hA i x) fun z => ?_).ne'
            rcases (sd_vt_zero (S.host N hN).mono Host.hA i x).1 z.symm with r | r
            · exact no (⟨x, hx⟩, true) r
            · exact no (⟨x, hx⟩, false) (by show x - 1 = i; rw [r, add_sub_cancel_right])
          obtain ⟨e, rfl⟩ := ex
          have : e ∈ c.1 := by rw [h1]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩
          rw [h1'] at this; exact (Finset.mem_filter.1 this).2
        · have hu : sd (S.host N hN).zs j q.1.2 = 0 := hu
          have ex : ∃ e, nmB e = j := by
            by_contra no
            push Not at no
            refine absurd hu (posB g2 c2 (sd (S.host N hN).zs j) (fun s t st p p' => sd_comb j st p p') fun x hx => lt_of_le_of_ne (sd_vt_nonneg Host.zs_mono Host.hB j x) fun z => ?_).ne'
            rcases (sd_vt_zero Host.zs_mono Host.hB j x).1 z.symm with r | r
            · exact no (⟨x, hx⟩, true) r
            · exact no (⟨x, hx⟩, false) (by show x - 1 = j; rw [r, add_sub_cancel_right])
          obtain ⟨e, rfl⟩ := ex
          have : e ∈ c.2.1 := by rw [h2]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩
          rw [h2'] at this; exact (Finset.mem_filter.1 this).2
        · have : (i, t) ∈ c.2.2.1 := by rw [h3]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩
          rw [h3'] at this; exact (Finset.mem_filter.1 this).2
        · exact absurd hu (over_win g1 g2 g3 hk.le l).ne'
        · have : l ∈ c.2.2.2 := by rw [h4]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩
          rw [h4'] at this; exact (Finset.mem_filter.1 this).2
      -- a small move along the line through q and q'
      have near : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ u, 0 ≤ (1 - ε) * (S.host N hN).fn u q + ε * (S.host N hN).fn u q' ∧ 0 ≤ (1 + ε) * (S.host N hN).fn u q + -ε * (S.host N hN).fn u q' := by
        haveI : Finite (S.host N hN).U := Finite.of_injective (fun u => (match u with
          | .a i => .inl i | .b j => .inr (.inl j) | .c i t => .inr (.inr (.inl (i, t))) | .k k => .inr (.inr (.inr (.inl k))) | .u k => .inr (.inr (.inr (.inr k))) :
          Fin (S.host N hN).nA ⊕ Fin (S.host N hN).nB ⊕ (Fin r × Bool) ⊕ (S.host N hN).Kn ⊕ (S.host N hN).Ku)) (by
            intro u v e
            cases u <;> cases v <;> simp at e ⊢ <;> assumption)
        refine Filter.eventually_all.2 fun u => ?_
        rcases (qQ u).eq_or_lt with z | z
        · refine Filter.Eventually.of_forall fun ε => ?_
          rw [zz u z.symm, ← z]; simp
        · have t1 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < (1 - ε) * (S.host N hN).fn u q + ε * (S.host N hN).fn u q' := by
            refine Filter.Tendsto.eventually_const_lt (u := 0) (v := (1 - 0) * (S.host N hN).fn u q + 0 * (S.host N hN).fn u q') (by simpa using z) ?_
            exact tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0)
          have t2 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < (1 + ε) * (S.host N hN).fn u q + -ε * (S.host N hN).fn u q' := by
            refine Filter.Tendsto.eventually_const_lt (u := 0) (v := (1 + 0) * (S.host N hN).fn u q + -0 * (S.host N hN).fn u q') (by simpa using z) ?_
            exact tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0)
          filter_upwards [t1, t2] with ε a b
          exact ⟨a.le, b.le⟩
      obtain ⟨ε, h, e0⟩ := (near.and self_mem_nhdsWithin).exists
      have e0 : 0 < ε := e0
      have := ext ((1 - ε) • q + ε • q') (fun u => by rw [Host.fn_comb u (by ring)]; exact (h u).1) ((1 + ε) • q + (-ε) • q') (fun u => by rw [Host.fn_comb u (by ring)]; exact (h u).2) ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
      have k : ε • (q' - q) = 0 := by
        have k : ε • (q' - q) = ((1 - ε) • q + ε • q') - q := by module
        rw [k, this, sub_self]
      exact (sub_eq_zero.1 ((smul_eq_zero.1 k).resolve_left e0.ne')).symm)
  refine ⟨key.1, key.2.trans ?_⟩
  simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_bool, Fintype.card_fin, Fintype.card_sum]
  unfold bU
  have p2 : 0 < 2 := by norm_num
  refine Nat.mul_le_mul (Nat.pow_le_pow_right p2 (by omega)) (Nat.mul_le_mul (Nat.pow_le_pow_right p2 (by omega)) (Nat.mul_le_mul (Nat.pow_le_pow_right p2 (by omega)) (Nat.pow_le_pow_right p2 (by omega))))

theorem f_d1 (k) : {F | ∃ q ∈ (S.host N hN).Ex, F = (S.host N hN).zer q ∧ (S.host N hN).fn (.k k) q = 0}.ncard ≤ bU S + 5 * ((S.L + 30 + 1 + S.f) * (S.L + 30 + 1)) * 2 ^ r := by
  obtain ⟨fin, few⟩ := f_few (S := S) (hN := hN) k
  have key := Host.ncard_le (γ := fin.toFinset × Finset (Fin r)) {q | q ∈ (S.host N hN).Ex ∧ (S.host N hN).capn k q.1 = 0 ∧ ∀ k, (S.host N hN).capu k q ≠ 0}
    (fun q c => q.1 = c.1.1 ∧ q.2 = fun i => if i ∈ c.2 then (1 : ℝ) else 0) (fun q hq => by
      obtain ⟨m, J, hJ⟩ := Host.ex_prod hq.1 hq.2.2
      exact ⟨(⟨q.1, fin.mem_toFinset.2 ⟨m, hq.2.1⟩⟩, J), rfl, hJ⟩) (fun q _ q' _ c h h' => Prod.ext (h.1.trans h'.1.symm) (h.2.trans h'.2.symm))
  have d2 := f_d2 (S := S) (hN := hN)
  have sub : {F | ∃ q ∈ (S.host N hN).Ex, F = (S.host N hN).zer q ∧ (S.host N hN).fn (.k k) q = 0} ⊆ (S.host N hN).zer '' ({q | q ∈ (S.host N hN).Ex ∧ ∃ k, (S.host N hN).capu k q = 0} ∪ {q | q ∈ (S.host N hN).Ex ∧ (S.host N hN).capn k q.1 = 0 ∧ ∀ k, (S.host N hN).capu k q ≠ 0}) := by
    rintro _ ⟨q, hq, rfl, h⟩
    refine ⟨q, ?_, rfl⟩
    by_cases c : ∃ k, (S.host N hN).capu k q = 0
    · exact Or.inl ⟨hq, c⟩
    · push Not at c; exact Or.inr ⟨hq, h, c⟩
  have fu := d2.1.union key.1
  refine (Set.ncard_le_ncard sub (fu.image _)).trans ((Set.ncard_image_le fu).trans ((Set.ncard_union_le _ _).trans (add_le_add d2.2 (key.2.trans ?_))))
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_finset, Fintype.card_fin, ← Set.ncard_eq_toFinset_card _ fin]
  exact Nat.mul_le_mul_right _ few

theorem f_d1' (k) : {F | ∃ q ∈ (S.host N hN).Ex, F = (S.host N hN).zer q ∧ (S.host N hN).fn (.u k) q = 0}.ncard ≤ bU S := by
  have d2 := f_d2 (S := S) (hN := hN)
  refine (Set.ncard_le_ncard (t := (S.host N hN).zer '' {q | q ∈ (S.host N hN).Ex ∧ ∃ k, (S.host N hN).capu k q = 0}) ?_ (d2.1.image _)).trans ((Set.ncard_image_le d2.1).trans d2.2)
  rintro _ ⟨q, hq, rfl, h⟩
  exact ⟨q, ⟨hq, k, h⟩, rfl⟩

/-! ### 4. (e) and (f) -/
theorem f_e (i : Fin r) : ∃ x z, ∀ J, (S.host N hN).valid x z J ↔ i ∈ J := by
  have h1 := S.hk; have h2 := S.hb; have h3 := S.hL
  have hj := S.j1 (i, true)
  set m := S.ctr (i, true) with hm
  have hm' : m = S.k0 + S.H' + 10 * S.jj (i, true) := rfl
  obtain ⟨x, hx⟩ := (S.rng N ((m + 1 : ℕ) : ℝ)).2 (Or.inl ⟨m + 1, by omega, rfl⟩)
  let z : Fin (S.host N hN).nB := ⟨S.b0, by show _ < N + 101; omega⟩
  have wx : |S.xs N x - S.k0| ≤ (S.W : ℝ) := by
    rw [hx]
    have a : ((m + 1 : ℕ) : ℝ) ≤ S.k0 + S.W := by exact_mod_cast (by simp only [W]; omega : m + 1 ≤ S.k0 + S.W)
    have b : (S.k0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : S.k0 ≤ m + 1)
    have W0 : (0 : ℝ) ≤ S.W := Nat.cast_nonneg _
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have wz : |(z.val : ℝ) - S.b0| ≤ (S.W : ℝ) := by
    show |(S.b0 : ℝ) - S.b0| ≤ _; rw [sub_self, abs_zero]; exact Nat.cast_nonneg _
  -- the values of the linking caps
  have val : ∀ c J, (S.host N hN).capu (.inr c) ((S.host N hN).pt x z J) = ((m + 1 : ℕ) - (S.ctr c : ℝ)) ^ 2 - 4 + 3 * (if c.1 ∈ J then (1 : ℝ) else 0) := fun c J => by
    show lk (S.ctr c) S.b0 c.1 ((S.host N hN).pt x z J) = _
    rw [lk_apply]
    show (S.xs N x ^ 2 - 2 * (S.ctr c : ℝ) * S.xs N x + (S.ctr c : ℝ) ^ 2) + ((S.b0 : ℝ) ^ 2 - 2 * S.b0 * S.b0 + (S.b0 : ℝ) ^ 2) - 4 + 3 * (if c.1 ∈ J then (1 : ℝ) else 0) = _
    rw [hx]; ring
  refine ⟨x, z, fun J => ⟨fun h => ?_, fun h => valid_iff.2 ⟨fun k => (win_pos k x z wx wz).le, ?_⟩⟩⟩
  · by_contra c
    have := (valid_iff.1 h).2 (.inr (i, true))
    rw [val, ite_eq_right c] at this
    have : (0 : ℝ) ≤ ((m + 1 : ℕ) - (m : ℝ)) ^ 2 - 4 + 3 * 0 := this
    push_cast at this; norm_num at this
  · rintro (k | c)
    · by_contra q
      push Not at q
      have := (S.U1 N hN k ((S.host N hN).pt x z J) (vt_mem (S.host N hN).mono Host.hA x) (vt_mem Host.zs_mono Host.hB z) (lev J) q.le).1
      have : S.xs N x ^ 2 - 2 * S.k0 * S.xs N x + (S.k0 : ℝ) ^ 2 - (S.H' : ℝ) ^ 2 ≤ 0 := this
      rw [hx] at this
      have b : (S.k0 : ℝ) + S.H' + 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : S.k0 + S.H' + 1 ≤ m + 1)
      have H0 : (0 : ℝ) ≤ S.H' := Nat.cast_nonneg _
      nlinarith
    · rw [val]
      by_cases e : c = (i, true)
      · subst e
        rw [ite_eq_left h]
        show (0 : ℝ) ≤ ((m + 1 : ℕ) - (m : ℝ)) ^ 2 - 4 + 3 * 1
        push_cast; norm_num
      · have ne : S.jj c ≠ S.jj (i, true) := fun q => e (S.jinj q)
        have hc' : S.ctr c = S.k0 + S.H' + 10 * S.jj c := rfl
        have : (4 : ℝ) ≤ ((m + 1 : ℕ) - (S.ctr c : ℝ)) ^ 2 := by
          rcases Nat.lt_or_gt_of_ne ne with q | q
          · have : (S.ctr c : ℝ) + 2 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : S.ctr c + 2 ≤ m + 1)
            nlinarith
          · have : ((m + 1 : ℕ) : ℝ) + 2 ≤ (S.ctr c : ℝ) := by exact_mod_cast (by omega : m + 1 + 2 ≤ S.ctr c)
            nlinarith
        have := (lev J c.1).1
        linarith

theorem f_f (x : Fin (S.host N hN).nA) (z : Fin (S.host N hN).nB) (hx : S.xs N x = 0) (hz : (S.host N hN).zs z < N) (J) : (∀ k, 0 < (S.host N hN).capn k ((S.host N hN).cell x z)) ∧ ∀ k, 0 < (S.host N hN).capu k ((S.host N hN).pt x z J) := by
  have hz : z.val < N := by have h : (z.val : ℝ) < N := hz; exact_mod_cast h
  have c := code_int (hN := hN) x 0 (by rw [hx]; simp)
  constructor
  · rintro (k | k)
    · by_contra q
      have := ar_low (k := k) (not_lt.1 q); omega
    · exact fr_pos (np_low (S.ok N hN) _ _ _ (by omega) (by omega))
  · intro k
    by_contra q
    have a := (abs_le.1 (up_win (not_lt.1 q)).1).1
    rw [hx] at a
    have k1 : (S.W : ℝ) + 10 < S.k0 := by exact_mod_cast (by have := S.hk; simp only [W]; omega : S.W + 10 < S.k0)
    linarith

/-! ### 5. The lemma -/
/-- the bound for all "bounded numbers" -/
def bd0 (S : Src r) : ℕ := bU S + 5 * ((S.L + 30 + 1 + S.f) * (S.L + 30 + 1)) * 2 ^ r + S.L + 2 * S.f + 40

/-- SOURCE: "(a) The numbers n_A and n_B of the columns and of the rows satisfy n_A - n_B = f ≥ 1. (b) In each row and in each column the number of the cells that are valid at all levels is at least N_*/4 minus a bounded number.
(c) The first and the last column and the first and the last row have no empty cell. Every other column and every other row has one. The column N₁+1 and the row M₁+1 have at least N_*/2 minus a bounded number of empty cells. A column x ≤ 100 and a row z ≤ 100 have a bounded number of empty cells.
(d) A cap lies on a bounded number of facets of the host. On each edge of A × B at most one point other than a cell is a vertex of {q ∈ A × B : all frame caps and arithmetic caps are ≥ 0}. (e) A cell outside of the window is valid at all levels or empty.
For each i there is a cell σ_i such that (σ_i, J) is valid exactly for the levels J ∋ i. (f) At the cells (0, z) with 0 < z < M₁ and at all levels all caps are positive."
HAND PROOF. The frame caps are the explicit functions of [MF, Section A.3]; their signs at a cell depend only on the row `z`, on the number of the column and on `⌊x⌋ + ⌈x⌉` (`fr_sign`). The caps of the types 1, 2, 3 are `≤ 0` only in the regions I, II, those of the types 4, 5, 6 in III, IV, those of type 7 in V. Cells of different regions are not equal and not neighbours.
In one region the offsets of the columns or rows modulo 2, 3, 4 (and the places `≡ 3, 7` modulo 12) give (S0) and (S1) (`fS0`, `fS1A`, `fS1B`). With (S0) and (S1) no point of `A × B` has two negative caps, so a vertex of `{caps ≥ 0}` is a cell or the only zero of a cap inside an edge with one end in its hole (`Sep.nod`, `Sep.on`, `Sep.one`).
(b) In a row the integer columns `i < N - 5` of one residue class modulo 4 (types 4, 6) or 3 (type 5) are in no hole; the same for the columns. (c) Type 1 with `s = 0` in the even rows has the hole column `N + 1`, type 4 with `s = 0` in the even columns has the hole row `N + 1`.
(d) A cap is `≤ 0` only in a box of at most `L + 31` integer columns and rows, and each such cell gives at most 5 vertices. There all other caps are positive, and only sides at columns and rows of the window can be 0; an extreme point is determined by the set of the functions that are 0 at it.
So the number of these vertices is at most the number of the subsets of a set of bounded size. (e) `σ_i = (m + 1, b₀)` with a linking cap of `i`. (f) `0 ≤ N - 2`, `z ≤ N - 1`, and the window has columns `> 10`.
FIDELITY. `N` is `N_* = N₁ = M₁`; `b` is one bound for all "bounded numbers", it depends on the data `S` and not on `N`; the lemma holds for all `N` with `L + 10 ≤ N` and `2^(r+8)(b+1) ≤ N`. The frame caps, the linking caps, the columns, the rows and `A`, `B`, `Q` are explicit; "`p` is on a facet" is "`p` is 0 at the vertex `q` of `Q`".
`Facts` lists (b), (c), (d), the second sentence of (e), and (f); CITED FROM [MF, APPENDIX A] AS HYPOTHESES (fields of `Src`), as the text before the lemma recalls them, because the paper does not define these objects:
the arithmetic caps are a finite family of functions on `A × B` with `≤ 0` only at `10 ≤ x ≤ L`, `2 ≤ z ≤ L` (Step A.f), positive in the window (B1), with (S0) and (S1) among themselves; the places of the columns that are not integers are `≡ 3` or `7` modulo 12 (Section A.3).
(S0) and (S1) for the frame caps, (S0) and (S1) between frame caps and arithmetic caps, Step A.e and Step A.g of [MF] are proved here. `src_ex` shows that such data exist for each `r`. -/
theorem lem_facts (S : Src r) : ∃ b : ℕ, ∀ N (hN : S.L + 10 ≤ N), 2 ^ (r + 8) * (b + 1) ≤ N →
    (S.host N hN).nA - (S.host N hN).nB = S.f ∧ 1 ≤ S.f ∧ (S.host N hN).Facts b ∧
    (∀ x z, ¬ (|S.xs N x - S.k0| ≤ (S.W : ℝ) ∧ |(z.val : ℝ) - S.b0| ≤ (S.W : ℝ)) → (∀ J, (S.host N hN).valid x z J) ∨ (S.host N hN).emp x z) ∧
    ∀ k, {F | ∃ q ∈ (S.host N hN).Ex, F = (S.host N hN).zer q ∧ (S.host N hN).fn (.u k) q = 0}.ncard ≤ b := by
  refine ⟨bd0 S, fun N hN big => ?_⟩
  have big' : 200 ≤ N := by
    have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have e : 2 ^ (r + 8) = 256 * 2 ^ r := by ring
    rw [e] at big
    have : 256 * 1 * 1 ≤ 256 * 2 ^ r * (bd0 S + 1) := Nat.mul_le_mul (Nat.mul_le_mul le_rfl this) (by omega)
    omega
  have bb : bU S + 5 * ((S.L + 30 + 1 + S.f) * (S.L + 30 + 1)) * 2 ^ r + S.L + 2 * S.f + 40 = bd0 S := rfl
  refine ⟨?_, S.f1, ?_, fun x z h => all_or x z h, fun k => (f_d1' k).trans (by omega)⟩
  · show N + 101 + S.f - (N + 101) = S.f; omega
  · exact {
      fb := by show S.f ≤ _; omega
      row := fun z => by have := f_row (S := S) (hN := hN) z; show N ≤ _; omega
      col := fun x => by have := f_col (S := S) (hN := hN) x; show N ≤ _; omega
      c1A := fun x h z => f_c1 x z (Or.inl h)
      c1B := fun z h x => f_c1 x z (Or.inr h)
      c2A := f_c2A
      c2B := f_c2B
      c3A := fun x h => by have := f_c3A (S := S) (hN := hN) x h; show N ≤ _; omega
      c3B := fun z h => by have := f_c3B (S := S) (hN := hN) z h; show N ≤ _; omega
      c4A := fun x h => (f_c4A (S := S) (hN := hN) x h big').trans (by omega)
      c4B := fun z h => (f_c4B (S := S) (hN := hN) z h big').trans (by omega)
      d1 := fun k => (f_d1 k).trans (by omega)
      d2 := ⟨f_d2.1, f_d2.2.trans (by omega)⟩
      d3 := fun p hp => sep.on hp
      d3A := fun i z p hp p' hp' h h' => (sep.one hp hp').1 i z h h'
      d3B := fun x j p hp p' hp' h h' => (sep.one hp hp').2 x j h h'
      e := f_e
      f := fun x z hx _ hz J => f_f x z hx hz J
      big := big }

end Src

end PL.N2.Ex
