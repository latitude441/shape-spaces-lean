/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.FactA

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the properties (L4) and (L6) of the large hosts in Section 4.1. Written from the Lean proof.

sep. For two frame caps the statement is that of the file on the separation of the frame caps. For two caps of the arithmetic it is a hypothesis on the data. A cap of the arithmetic is <= 0 only at cells with 10 <= x <= L and 2 <= z <= L, and a frame cap only at cells with a column or a row of at least N - 5 or so, which is larger than L + 1. So a frame cap and a cap of the arithmetic are never <= 0 at the same cell or at neighbours.
win_pos and over_win. All these caps are positive at the cells of the window. A point of the product of the two polygons at which an upper cap or a linking cap is <= 0 is under the chords of the window in both polygons. There an affine function that is positive at the vertices of the window is positive (posA, posB). So all frame caps and caps of the arithmetic are positive at this point.
valid_iff. The sides and the cube forms are >= 0 at each cell and level. So a triple is valid exactly if all caps are >= 0 at it.
emp_of and all_or. If a cap that does not depend on the level is negative at a cell, the cell is empty. Outside the window all upper caps are positive at all levels. So a cell outside the window is valid at all levels or it is empty.
good. If a cell is outside the region of the arithmetic and no frame cap is negative there, all caps are >= 0 at it for all levels.

=== STATEMENTS
* sep : If one of two different caps that do not depend on the level is negative at a cell, the other one is positive at this cell and is not negative at the four neighbouring cells.
* bd : No cap that does not depend on the level is negative at a cell in the first or last column or in the first or last row.
* valid_iff : A column, a row and a level are a valid triple if and only if all caps are >= 0 at the point that belongs to them.
* all_or : A cell outside the window is valid at all levels, or it is valid at no level.
* good : A cell with a column or a row larger than L at which no frame cap can be negative is valid at all levels.
* over_win : At a point of the product of the two polygons and the cube at which some cap that depends on the level is <= 0, all other kinds of caps are positive.
-/

/-! # Nameless spaces: fact b

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PL.N2.Ex

open scoped Classical

theorem Cols.card' (S : Cols) (n : ℕ) : (((Finset.range n).image fun k : ℕ => (k : ℝ)) ∪ S.nons).card = n + S.f := by
  rw [Finset.card_union_of_disjoint, Cols.nons, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range, Finset.card_image_of_injective _ S.wi, Finset.card_univ, Fintype.card_fin]
  refine Finset.disjoint_left.2 fun u h1 h2 => ?_
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h1
  obtain ⟨i, -, h⟩ := Finset.mem_image.1 h2
  exact S.w_ne i k h

namespace Src

variable {r : ℕ} {S : Src r} {N : ℕ} {hN : S.L + 10 ≤ N}

/-! ### 1. Columns -/
theorem code_int (x : Fin (S.host N hN).nA) (i : ℤ) (h : S.xs N x = i) : S.C N x.val = 2 * i := by
  have c := S.cod N x.val
  rw [S.xe_val N x, h] at c
  have a := (c.le i).1 le_rfl
  have b := (c.ge i).1 le_rfl
  omega

theorem col_L (x : Fin (S.host N hN).nA) (i : ℤ) : (S.xs N x ≤ i ↔ S.C N x.val ≤ 2 * i) ∧ ((i : ℝ) ≤ S.xs N x ↔ 2 * i ≤ S.C N x.val) := by
  have c := S.cod N x.val
  rw [S.xe_val N x] at c
  exact ⟨c.ge i, c.le i⟩

/-- the integer `i ≥ L` is the column number `i + f` -/
theorem idx {i : ℕ} (h1 : S.L ≤ i) (h2 : i ≤ N + 100) (hN : S.L + 10 ≤ N) : ∃ t : Fin (S.host N hN).nA, t.val = i + S.f ∧ S.xs N t = i := by
  obtain ⟨t, ht⟩ := (S.rng N i).2 (Or.inl ⟨i, h2, rfl⟩)
  refine ⟨t, ?_, ht⟩
  have e : (Finset.Iio t).image (S.xs N) = ((Finset.range i).image fun k : ℕ => (k : ℝ)) ∪ S.nons := by
    ext u
    rw [Finset.mem_image, Finset.mem_union, Finset.mem_image, Cols.nons, Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have lt := S.mono N (Finset.mem_Iio.1 hs)
      rcases (S.rng N _).1 ⟨s, rfl⟩ with ⟨k, hk, h⟩ | ⟨j, h⟩
      · left; refine ⟨k, Finset.mem_range.2 ?_, h.symm⟩
        rw [h, ht] at lt; exact_mod_cast lt
      · right; exact ⟨j, Finset.mem_univ _, h.symm⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨j, -, rfl⟩)
      · obtain ⟨s, hs⟩ := (S.rng N k).2 (Or.inl ⟨k, by have := Finset.mem_range.1 hk; omega, rfl⟩)
        refine ⟨s, Finset.mem_Iio.2 ((S.mono N).lt_iff_lt.1 ?_), hs⟩
        rw [hs, ht]; exact_mod_cast Finset.mem_range.1 hk
      · obtain ⟨s, hs⟩ := (S.rng N (S.w j)).2 (Or.inr ⟨j, rfl⟩)
        refine ⟨s, Finset.mem_Iio.2 ((S.mono N).lt_iff_lt.1 ?_), hs⟩
        obtain ⟨p, p1, p2, p3, -⟩ := S.wp j
        rw [hs, ht]; have : (p : ℝ) + 1 ≤ i := by exact_mod_cast (by omega : p + 1 ≤ i)
        linarith
  have := congrArg Finset.card e
  rw [S.card', Finset.card_image_of_injective _ (S.mono N).injective, Fin.card_Iio] at this
  exact this

theorem col_top (x : Fin (S.host N hN).nA) : S.xs N x ≤ ((N + 100 : ℕ) : ℝ) ∧ 0 ≤ S.xs N x := by
  rcases (S.rng N _).1 ⟨x, rfl⟩ with ⟨k, hk, h⟩ | ⟨j, h⟩
  · rw [h]; exact ⟨by exact_mod_cast hk, Nat.cast_nonneg _⟩
  · obtain ⟨p, p1, p2, p3, -⟩ := S.wp j
    rw [h]; have : (p : ℝ) + 1 ≤ ((N + 100 : ℕ) : ℝ) := by exact_mod_cast (by omega : p + 1 ≤ N + 100)
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    exact ⟨by linarith, by linarith⟩

/-- the column number `t` is at most `t` -/
theorem le_idx (hN : S.L + 10 ≤ N) (x : Fin (N + 101 + S.f)) : S.xs N x ≤ x.val := by
  by_contra q
  push Not at q
  have : ((Finset.range (x.val + 1)).image fun k : ℕ => (k : ℝ)) ⊆ (Finset.Iio x).image (S.xs N) := fun u hu => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hu
    have hk := Finset.mem_range.1 hk
    have lt : (k : ℝ) < S.xs N x := lt_of_le_of_lt (by exact_mod_cast (by omega : k ≤ x.val)) q
    have : k < N + 100 := by exact_mod_cast lt.trans_le (col_top (hN := hN) x).1
    obtain ⟨s, hs⟩ := (S.rng N k).2 (Or.inl ⟨k, by omega, rfl⟩)
    exact Finset.mem_image.2 ⟨s, Finset.mem_Iio.2 ((S.mono N).lt_iff_lt.1 (by rw [hs]; exact lt)), hs⟩
  have := Finset.card_le_card this
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range, Finset.card_image_of_injective _ (S.mono N).injective, Fin.card_Iio] at this
  omega

theorem first (x : Fin (S.host N hN).nA) (h : x = 0) : S.xs N x = 0 := by
  subst h
  have a := le_idx hN (0 : Fin (S.host N hN).nA)
  have b := (col_top (hN := hN) (0 : Fin (S.host N hN).nA)).2
  have : ((0 : Fin (S.host N hN).nA).val : ℝ) = 0 := by simp
  linarith

theorem last (x : Fin (S.host N hN).nA) (h : x + 1 = 0) : S.xs N x = ((N + 100 : ℕ) : ℝ) := by
  have hv := last_val h Host.hA
  obtain ⟨t, t1, t2⟩ := idx (S := S) (N := N) (i := N + 100) (by omega) le_rfl hN
  have : x = t := Fin.ext (by
    have e : (S.host N hN).nA = N + 101 + S.f := rfl
    omega)
  rw [this]; exact t2

theorem lastB (z : Fin (S.host N hN).nB) (h : z + 1 = 0) : z.val = N + 100 := by
  have hv := last_val h Host.hB
  have e : (S.host N hN).nB = N + 101 := rfl
  omega

theorem code_first (x : Fin (S.host N hN).nA) (h : x = 0) : S.C N x.val = 0 := by
  have := code_int x 0 (by rw [first x h]; simp); simpa using this

theorem code_last (x : Fin (S.host N hN).nA) (h : x + 1 = 0) : S.C N x.val = 2 * (N + 100) :=
  code_int x (N + 100) (by rw [last x h]; push_cast; ring)

/-! ### 2. Signs -/
theorem regs (ok : CodeOK N S.f (S.C N)) (k : Fr N S.f) (t : ℕ) (z : ℤ) (h : Np (S.C N) k t z) : (∃ n, RA N n (S.C N t) z) ∨ (∃ n, RB N n (S.C N t) z) ∨ RV N (S.C N t) z := by
  rcases fam k with a | a | a
  · obtain ⟨n, r, -⟩ := toA k a t z h; exact Or.inl ⟨n, r⟩
  · obtain ⟨n, r, -⟩ := toB ok k a.1 a.2 t z h; exact Or.inr (Or.inl ⟨n, r⟩)
  · exact Or.inr (Or.inr (toV k a t z h))

/-- the frame caps are positive at `x ≤ N - 2`, `z ≤ N - 1` -/
theorem np_low (ok : CodeOK N S.f (S.C N)) (k : Fr N S.f) (t : ℕ) (z : ℤ) (h1 : S.C N t ≤ 2 * N - 4) (h2 : z ≤ N - 1) : ¬ Np (S.C N) k t z := fun h => by
  rcases regs ok k t z h with ⟨n, r⟩ | ⟨n, r⟩ | r
  · unfold RA at r; omega
  · unfold RB at r; omega
  · unfold RV at r; omega

theorem fr_pos {k : Fr N S.f} {x : Fin (S.host N hN).nA} {z : Fin (S.host N hN).nB} (h : ¬ Np (S.C N) k x.val z.val) : 0 < fcap (S.xe N) (S.C N) k ((S.host N hN).cell x z) := not_le.1 (mt (fr_sign k x z).1 h)

theorem fr_nn {k : Fr N S.f} {x : Fin (S.host N hN).nA} {z : Fin (S.host N hN).nB} (h : ¬ Ng (S.C N) k x.val z.val) : 0 ≤ fcap (S.xe N) (S.C N) k ((S.host N hN).cell x z) := not_lt.1 (mt (fr_sign k x z).2 h)

/-- the holes are not in the first or last row or column -/
theorem ng_bd (k : Fr N S.f) (x : Fin (S.host N hN).nA) (z : ℤ) (h : Ng (S.C N) k x.val z) : (x ≠ 0 ∧ x + 1 ≠ 0) ∧ 1 ≤ z ∧ z ≤ N + 99 := by
  have ok := S.ok N hN
  have c := (ok.c x.val x.2).2
  have hz : 1 ≤ z ∧ z ≤ N + 99 := by
    rcases regs ok k _ z (ng_np k _ z h) with ⟨n, r⟩ | ⟨n, r⟩ | r
    · have e := even_of c r
      clear c r
      rcases k with ⟨z0, s⟩ | z0 | z0 | ⟨t0, s⟩ | i0 | i0 | q <;> (try fin_cases q) <;> simp only [Ng] at h
      · have := z0.2; omega
      · have := z0.2; omega
      · have := z0.2; omega
      · have := mm_cases N (S.C N (t0 + 1)); have := s.2; omega
      · have := mm_cases N (2 * (i0 + 1)); omega
      · have := mm_cases N (2 * (i0 + 2)); omega
      all_goals omega
    · unfold RB at r; omega
    · unfold RV at r; omega
  have hC : (0 < S.C N x.val ∧ S.C N x.val < 2 * (N + 100)) ∨ (1 ≤ x.val ∧ x.val ≤ N + 99 + S.f) := by
    rcases fam k with a | a | a
    · obtain ⟨n, r, -⟩ := toA k a _ z (ng_np k _ z h); left; unfold RA at r; omega
    · clear c hz ok
      rcases k with ⟨z0, s⟩ | z0 | z0 | ⟨t0, s⟩ | i0 | i0 | q <;> simp only [Fr.ty] at a <;> try omega
      · right; simp only [Ng] at h; have := t0.2; omega
      · left; simp only [Ng] at h; have := i0.2; omega
      · left; simp only [Ng] at h; have := i0.2; omega
    · have r := toV k a _ z (ng_np k _ z h); left; unfold RV at r; omega
  refine ⟨⟨fun q => ?_, fun q => ?_⟩, hz⟩
  · have := code_first x q
    have : x.val = 0 := by rw [q]; simp
    omega
  · have := code_last x q
    have hv := last_val q Host.hA
    have e : (S.host N hN).nA = N + 101 + S.f := rfl
    omega

theorem ar_low {k : S.KA} {x : Fin (S.host N hN).nA} {z : Fin (S.host N hN).nB} (h : S.capA k ((S.host N hN).cell x z) ≤ 0) : 20 ≤ S.C N x.val ∧ S.C N x.val ≤ 2 * S.L ∧ 2 ≤ z.val ∧ z.val ≤ S.L := by
  rw [cell_eq] at h
  obtain ⟨a, b, c, d⟩ := S.A1 k _ _ (S.isCol N x) h
  have := (col_L (hN := hN) x 10).2.1 (by push_cast; exact a)
  have := (col_L (hN := hN) x S.L).1.1 (by push_cast; exact b)
  exact ⟨by omega, by omega, c, d⟩

theorem succA (i : Fin (S.host N hN).nA) (h : i + 1 ≠ 0) : (i + 1).val = i.val + 1 := succ_val h Host.hA

theorem succB (i : Fin (S.host N hN).nB) (h : i + 1 ≠ 0) : (i + 1).val = i.val + 1 := succ_val h Host.hB

/-- no cap has a hole cell in the first or last column or row -/
theorem bd {k} {x : Fin (S.host N hN).nA} {z : Fin (S.host N hN).nB} (h : (S.host N hN).capn k ((S.host N hN).cell x z) < 0) : (x ≠ 0 ∧ x + 1 ≠ 0) ∧ z ≠ 0 ∧ z + 1 ≠ 0 := by
  rcases k with k | k
  · have a := ar_low (k := k) (le_of_lt h)
    refine ⟨⟨fun q => ?_, fun q => ?_⟩, fun q => ?_, fun q => ?_⟩
    · have := code_first x q; omega
    · have := code_last x q; omega
    · have : z.val = 0 := by rw [q]; simp
      omega
    · have := lastB z q; omega
  · obtain ⟨a, b, c⟩ := ng_bd k x z.val ((fr_sign k x z).2 h)
    refine ⟨a, fun q => ?_, fun q => ?_⟩
    · have : z.val = 0 := by rw [q]; simp
      omega
    · have := lastB z q; omega

/-- (S0) and (S1) for all caps of the host that do not depend on `s` -/
theorem sep : (S.host N hN).Sep := by
  have ok := S.ok N hN
  refine ⟨?_, ?_, ?_⟩
  · intro k k' x z kk h
    rcases k with k | k <;> rcases k' with k' | k'
    · exact S.A3 k k' _ _ (S.isCol N x) (fun q => kk (congrArg _ q)) h
    · have a := ar_low (k := k) (le_of_lt h)
      exact fr_pos (np_low ok _ _ _ (by omega) (by omega))
    · by_contra c
      have a := ar_low (k := k') (not_lt.1 c)
      exact np_low ok k _ _ (by omega) (by omega) (ng_np _ _ _ ((fr_sign k x z).2 h))
    · exact fr_pos fun p => fS0 ok (fun q => kk (congrArg _ q)) x.2 ((fr_sign k x z).2 h) p
  · intro k k' i z kk h h'
    have i0 := (bd h).1.2
    have sv := succA i i0
    have hs : i.val + 1 < N + 101 + S.f := by have := (i + 1).2; rw [sv] at this; exact this
    have n := ok.n i.val hs
    rcases k with k | k <;> rcases k' with k' | k'
    · let i' : Fin (S.host N hN).nA := i + 1
      refine S.A4 k k' _ _ _ (S.isCol N i) (S.isCol N i') (S.mono N (Fin.lt_def.2 (by omega))) (fun v hv hvv => ?_) (fun q => kk (congrArg _ q)) h h'
      have : ∃ s, S.xs N s = v := by
        refine (S.rng N v).2 ?_
        rcases hv with ⟨k, rfl⟩ | hv
        · left; refine ⟨k, ?_, rfl⟩
          have : (k : ℝ) < ((N + 100 : ℕ) : ℝ) := hvv.2.trans_le (col_top i').1
          have : k < N + 100 := by exact_mod_cast this
          omega
        · exact Or.inr hv
      obtain ⟨s, rfl⟩ := this
      have a := Fin.lt_def.1 ((S.mono N).lt_iff_lt.1 hvv.1)
      have b : s.val < i'.val := Fin.lt_def.1 ((S.mono N).lt_iff_lt.1 hvv.2)
      have b' : i'.val = i.val + 1 := sv
      omega
    · have a := ar_low (k := k) (le_of_lt h)
      have := (fr_sign k' (i + 1) z).2 h'
      rw [sv] at this
      exact np_low ok k' _ _ (by omega) (by omega) (ng_np _ _ _ this)
    · have a := ar_low (k := k') (le_of_lt h')
      rw [sv] at a
      exact np_low ok k _ _ (by omega) (by omega) (ng_np _ _ _ ((fr_sign k i z).2 h))
    · have := (fr_sign k' (i + 1) z).2 h'
      rw [sv] at this
      exact fS1A ok (fun q => kk (congrArg _ q)) hs ((fr_sign k i z).2 h) this
  · intro k k' x j kk h h'
    have i0 := (bd h).2.2
    have sv := succB j i0
    rcases k with k | k <;> rcases k' with k' | k'
    · refine S.A5 k k' _ j.val (S.isCol N x) (fun q => kk (congrArg _ q)) h ?_
      have h' : S.capA k' (cl (S.xs N x) (j + 1).val) < 0 := h'
      rw [sv] at h'; exact h'
    · have a := ar_low (k := k) (le_of_lt h)
      have := (fr_sign k' x (j + 1)).2 h'
      rw [sv] at this
      exact np_low ok k' _ _ (by omega) (by push_cast; omega) (ng_np _ _ _ this)
    · have a := ar_low (k := k') (le_of_lt h')
      rw [sv] at a
      exact np_low ok k _ _ (by omega) (by omega) (ng_np _ _ _ ((fr_sign k x j).2 h))
    · have := (fr_sign k' x (j + 1)).2 h'
      rw [sv] at this
      push_cast at this
      exact fS1B ok (fun q => kk (congrArg _ q)) x.2 ((fr_sign k x j).2 h) this

/-! ### 3. The window -/
theorem sq_low {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : StrictMono x) (hn : 3 ≤ n) {p : ℝ × ℝ} (hp : p ∈ Pg x) : p.1 ^ 2 ≤ p.2 := by
  obtain ⟨i, i0, h1, h2⟩ := above hx hn hp
  have := hp i; unfold sd at this; rw [ite_eq_right i0] at this
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

theorem chord {q : Pt r} (h1 : q.1.1 ∈ Pg (S.host N hN).xs) (h2 : q.1.2 ∈ Pg (S.host N hN).zs) (h3 : ∀ i, 0 ≤ q.2 i ∧ q.2 i ≤ 1) {k} (h : (S.host N hN).capu k q ≤ 0) :
    q.1.1.2 - 2 * S.k0 * q.1.1.1 + (S.k0 : ℝ) ^ 2 - (S.W : ℝ) ^ 2 ≤ 0 ∧ q.1.2.2 - 2 * S.b0 * q.1.2.1 + (S.b0 : ℝ) ^ 2 - (S.W : ℝ) ^ 2 ≤ 0 := by
  have W0 : (S.H' : ℝ) + 20 * r + 20 = S.W := by push_cast; ring
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have H0 : (0 : ℝ) ≤ S.H' := Nat.cast_nonneg _
  rcases k with k | c
  · obtain ⟨a, b⟩ := S.U1 N hN k q h1 h2 h3 h
    have : (S.H' : ℝ) ^ 2 ≤ (S.W : ℝ) ^ 2 := pow_le_pow_left₀ H0 (by rw [← W0]; linarith) 2
    exact ⟨by linarith, by linarith⟩
  · have h : lk (S.ctr c) S.b0 c.1 q ≤ 0 := h
    rw [lk_apply] at h
    have s1 := sq_low (S.host N hN).mono Host.hA h1
    have s2 := sq_low (Host.zs_mono (H := S.host N hN)) Host.hB h2
    have s3 := (h3 c.1).1
    have e : ((S.ctr c : ℕ) : ℝ) = S.k0 + (S.H' + 10 * S.jj c) := by unfold ctr; push_cast; ring
    have j2 : (S.jj c : ℝ) ≤ 2 * r := by exact_mod_cast (S.j1 c).2
    have j1 : (0 : ℝ) ≤ S.jj c := Nat.cast_nonneg _
    set u := q.1.1.1
    set v := q.1.2.1
    set m : ℝ := ((S.ctr c : ℕ) : ℝ)
    have a1 : (u - m) ^ 2 ≤ q.1.1.2 - 2 * m * u + m ^ 2 := by nlinarith
    have a2 : (v - S.b0) ^ 2 ≤ q.1.2.2 - 2 * S.b0 * v + (S.b0 : ℝ) ^ 2 := by nlinarith
    have b1 : (u - m) ^ 2 ≤ 2 ^ 2 := by nlinarith [sq_nonneg (v - S.b0)]
    have b2 := abs_le.1 (abs_le_of_sq_le_sq b1 (by norm_num))
    set δ : ℝ := S.H' + 10 * S.jj c with hδ
    have d0 : 0 ≤ δ := by positivity
    have dW : δ + 2 ≤ S.W := by rw [← W0]; linarith
    constructor
    · have : q.1.1.2 - 2 * S.k0 * u + (S.k0 : ℝ) ^ 2 ≤ (δ + 2) ^ 2 := by
        have : q.1.1.2 ≤ 4 + 2 * m * u - m ^ 2 := by nlinarith [sq_nonneg (v - S.b0)]
        rw [e] at this b2
        nlinarith [mul_nonneg d0 (sub_nonneg.2 b2.2)]
      have : (δ + 2) ^ 2 ≤ (S.W : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) dW 2
      linarith
    · have : q.1.2.2 - 2 * S.b0 * v + (S.b0 : ℝ) ^ 2 ≤ 2 ^ 2 := by nlinarith [sq_nonneg (u - m)]
      have : (2 : ℝ) ^ 2 ≤ (S.W : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      linarith

theorem winA (hN : S.L + 10 ≤ N) : ∃ a b : Fin (S.host N hN).nA, a < b ∧ S.xs N a = S.k0 - S.W ∧ S.xs N b = S.k0 + S.W := by
  have h1 := S.hk; have h2 := S.hL
  obtain ⟨a, ha⟩ := (S.rng N ((S.k0 - S.W : ℕ) : ℝ)).2 (Or.inl ⟨S.k0 - S.W, by omega, rfl⟩)
  obtain ⟨b, hb⟩ := (S.rng N ((S.k0 + S.W : ℕ) : ℝ)).2 (Or.inl ⟨S.k0 + S.W, by simp only [W]; omega, rfl⟩)
  rw [Nat.cast_sub (by simp only [W]; omega)] at ha
  rw [Nat.cast_add] at hb
  refine ⟨a, b, (S.mono N).lt_iff_lt.1 ?_, ha, hb⟩
  rw [ha, hb]
  have : (0 : ℝ) < S.W := by exact_mod_cast (by simp only [W]; omega : 0 < S.W)
  linarith

theorem winB (hN : S.L + 10 ≤ N) : ∃ a b : Fin (S.host N hN).nB, a < b ∧ (S.host N hN).zs a = S.b0 - S.W ∧ (S.host N hN).zs b = S.b0 + S.W := by
  have h1 := S.hb; have h2 := S.hL
  refine ⟨⟨S.b0 - S.W, by show _ < N + 101; omega⟩, ⟨S.b0 + S.W, by show _ < N + 101; simp only [W]; omega⟩, Fin.lt_def.2 (by show S.b0 - S.W < S.b0 + S.W; simp only [W]; omega), ?_, ?_⟩
  · show ((S.b0 - S.W : ℕ) : ℝ) = _; rw [Nat.cast_sub (by simp only [W]; omega)]
  · show ((S.b0 + S.W : ℕ) : ℝ) = _; rw [Nat.cast_add]

/-- an affine function that is positive at the vertices of the window is positive at the points under the chord -/
theorem posA {p : ℝ × ℝ} (h1 : p ∈ Pg (S.host N hN).xs) (h : p.2 - 2 * S.k0 * p.1 + (S.k0 : ℝ) ^ 2 - (S.W : ℝ) ^ 2 ≤ 0) (G : ℝ × ℝ → ℝ) (hG : ∀ s t : ℝ, s + t = 1 → ∀ p q, G (s • p + t • q) = s * G p + t * G q)
    (pos : ∀ x : Fin (S.host N hN).nA, |S.xs N x - S.k0| ≤ (S.W : ℝ) → 0 < G (vt (S.host N hN).xs x)) : 0 < G p := by
  obtain ⟨a, b, ab, ha, hb⟩ := winA hN
  refine window (S.host N hN).mono Host.hA ab h1 ?_ G hG fun k k1 k2 => pos k ?_
  · have ha' : (S.host N hN).xs a = S.k0 - S.W := ha
    have hb' : (S.host N hN).xs b = S.k0 + S.W := hb
    rw [ha', hb']; nlinarith
  · have m1 := (S.mono N).monotone k1
    have m2 := (S.mono N).monotone k2
    rw [ha] at m1; rw [hb] at m2
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem posB {p : ℝ × ℝ} (h1 : p ∈ Pg (S.host N hN).zs) (h : p.2 - 2 * S.b0 * p.1 + (S.b0 : ℝ) ^ 2 - (S.W : ℝ) ^ 2 ≤ 0) (G : ℝ × ℝ → ℝ) (hG : ∀ s t : ℝ, s + t = 1 → ∀ p q, G (s • p + t • q) = s * G p + t * G q)
    (pos : ∀ x : Fin (S.host N hN).nB, |(S.host N hN).zs x - S.b0| ≤ (S.W : ℝ) → 0 < G (vt (S.host N hN).zs x)) : 0 < G p := by
  obtain ⟨a, b, ab, ha, hb⟩ := winB hN
  refine window Host.zs_mono Host.hB ab h1 ?_ G hG fun k k1 k2 => pos k ?_
  · rw [ha, hb]; nlinarith
  · have m1 := (Host.zs_mono (H := S.host N hN)).monotone k1
    have m2 := (Host.zs_mono (H := S.host N hN)).monotone k2
    rw [ha] at m1; rw [hb] at m2
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- the frame caps and the arithmetic caps are positive at the cells of the window -/
theorem win_pos (k) (x : Fin (S.host N hN).nA) (z : Fin (S.host N hN).nB) (h1 : |S.xs N x - S.k0| ≤ (S.W : ℝ)) (h2 : |(z.val : ℝ) - S.b0| ≤ (S.W : ℝ)) : 0 < (S.host N hN).capn k ((S.host N hN).cell x z) := by
  rcases k with k | k
  · exact S.A2 k _ _ (S.isCol N x) h1 h2
  · have a := (abs_le.1 h1).2
    have b := (abs_le.1 h2).2
    have hL := S.hL
    have c : S.xs N x ≤ ((S.L : ℤ) : ℝ) := by
      have : (S.k0 : ℝ) + S.W ≤ S.L := by exact_mod_cast hL.1
      push_cast; linarith
    have d : z.val ≤ S.L := by
      have : (S.b0 : ℝ) + S.W ≤ S.L := by exact_mod_cast hL.2
      exact_mod_cast (by linarith : (z.val : ℝ) ≤ S.L)
    have := (col_L (hN := hN) x S.L).1.1 c
    exact fr_pos (np_low (S.ok N hN) _ _ _ (by omega) (by omega))

theorem over_win {q : Pt r} (h1 : q.1.1 ∈ Pg (S.host N hN).xs) (h2 : q.1.2 ∈ Pg (S.host N hN).zs) (h3 : ∀ i, 0 ≤ q.2 i ∧ q.2 i ≤ 1) {k} (h : (S.host N hN).capu k q ≤ 0) (k') : 0 < (S.host N hN).capn k' q.1 := by
  obtain ⟨c1, c2⟩ := chord h1 h2 h3 h
  have cb : ∀ s t : ℝ, s + t = 1 → ∀ p p' : Pl, (S.host N hN).capn k' (s • p + t • p') = s * (S.host N hN).capn k' p + t * (S.host N hN).capn k' p' := fun s t st p p' => by
    rw [Convex.combo_affine_apply st]; rfl
  refine posA h1 c1 (fun p => (S.host N hN).capn k' (p, q.1.2)) (fun s t st p p' => ?_) fun x hx => ?_
  · show (S.host N hN).capn k' (s • p + t • p', q.1.2) = _
    rw [← cb s t st]; congr 1; refine Prod.ext rfl ?_
    show q.1.2 = s • q.1.2 + t • q.1.2; rw [← add_smul, st, one_smul]
  · refine posB h2 c2 (fun p => (S.host N hN).capn k' (vt (S.host N hN).xs x, p)) (fun s t st p p' => ?_) fun z hz => win_pos k' x z hx hz
    show (S.host N hN).capn k' (vt (S.host N hN).xs x, s • p + t • p') = _
    rw [← cb s t st]; congr 1; refine Prod.ext ?_ rfl
    show vt (S.host N hN).xs x = s • vt (S.host N hN).xs x + t • vt (S.host N hN).xs x; rw [← add_smul, st, one_smul]

theorem lev (J : Finset (Fin r)) (i : Fin r) : (0 : ℝ) ≤ (if i ∈ J then (1 : ℝ) else 0) ∧ (if i ∈ J then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num

theorem up_win {k} {x : Fin (S.host N hN).nA} {z : Fin (S.host N hN).nB} {J} (h : (S.host N hN).capu k ((S.host N hN).pt x z J) ≤ 0) : |S.xs N x - S.k0| ≤ (S.W : ℝ) ∧ |(z.val : ℝ) - S.b0| ≤ (S.W : ℝ) := by
  obtain ⟨a, b⟩ := chord (vt_mem (S.host N hN).mono Host.hA x) (vt_mem Host.zs_mono Host.hB z) (lev J) h
  have a : S.xs N x ^ 2 - 2 * S.k0 * S.xs N x + (S.k0 : ℝ) ^ 2 - (S.W : ℝ) ^ 2 ≤ 0 := a
  have b : (z.val : ℝ) ^ 2 - 2 * S.b0 * z.val + (S.b0 : ℝ) ^ 2 - (S.W : ℝ) ^ 2 ≤ 0 := b
  exact ⟨abs_le_of_sq_le_sq (by linarith) (Nat.cast_nonneg _), abs_le_of_sq_le_sq (by linarith) (Nat.cast_nonneg _)⟩

theorem valid_iff {x : Fin (S.host N hN).nA} {z : Fin (S.host N hN).nB} {J} : (S.host N hN).valid x z J ↔ (∀ k, 0 ≤ (S.host N hN).capn k ((S.host N hN).cell x z)) ∧ ∀ k, 0 ≤ (S.host N hN).capu k ((S.host N hN).pt x z J) := by
  constructor
  · exact fun h => ⟨fun k => h (.k k), fun k => h (.u k)⟩
  · rintro ⟨h1, h2⟩ (i | j | ⟨i, _ | _⟩ | k | k)
    · exact sd_vt_nonneg (S.host N hN).mono Host.hA i x
    · exact sd_vt_nonneg Host.zs_mono Host.hB j z
    · exact sub_nonneg.2 (lev J i).2
    · exact (lev J i).1
    · exact h1 k
    · exact h2 k

theorem emp_of {x : Fin (S.host N hN).nA} {z : Fin (S.host N hN).nB} {k} (h : (S.host N hN).capn k ((S.host N hN).cell x z) < 0) : (S.host N hN).emp x z := fun J v => absurd ((valid_iff.1 v).1 k) (not_le.2 h)

/-- (e), first sentence -/
theorem all_or (x : Fin (S.host N hN).nA) (z : Fin (S.host N hN).nB) (h : ¬ (|S.xs N x - S.k0| ≤ (S.W : ℝ) ∧ |(z.val : ℝ) - S.b0| ≤ (S.W : ℝ))) : (∀ J, (S.host N hN).valid x z J) ∨ (S.host N hN).emp x z := by
  by_cases c : ∃ k, (S.host N hN).capn k ((S.host N hN).cell x z) < 0
  · obtain ⟨k, hk⟩ := c; exact Or.inr (emp_of hk)
  · push Not at c
    exact Or.inl fun J => valid_iff.2 ⟨c, fun k => by by_contra q; push Not at q; exact h (up_win q.le)⟩

/-- a cell outside the region of the arithmetic at which no frame cap is negative is valid at all levels -/
theorem good {x : Fin (S.host N hN).nA} {z : Fin (S.host N hN).nB} (h : ∀ k : Fr N S.f, ¬ Ng (S.C N) k x.val z.val) (h' : 2 * (S.L : ℤ) < S.C N x.val ∨ S.L < z.val) : ∀ J, (S.host N hN).valid x z J := by
  have hL := S.hL
  have nw : ¬ (|S.xs N x - S.k0| ≤ (S.W : ℝ) ∧ |(z.val : ℝ) - S.b0| ≤ (S.W : ℝ)) := by
    rintro ⟨a, b⟩
    have a := (abs_le.1 a).2
    have b := (abs_le.1 b).2
    have c : S.xs N x ≤ ((S.L : ℤ) : ℝ) := by
      have : (S.k0 : ℝ) + S.W ≤ S.L := by exact_mod_cast hL.1
      push_cast; linarith
    have d : z.val ≤ S.L := by
      have : (S.b0 : ℝ) + S.W ≤ S.L := by exact_mod_cast hL.2
      exact_mod_cast (by linarith : (z.val : ℝ) ≤ S.L)
    have := (col_L (hN := hN) x S.L).1.1 c
    omega
  refine fun J => valid_iff.2 ⟨?_, fun k => by by_contra q; push Not at q; exact nw (up_win q.le)⟩
  rintro (k | k)
  · by_contra q
    have := ar_low (k := k) (not_le.1 q).le
    omega
  · exact fr_nn (h k)

end Src

end PL.N2.Ex
