/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Faces.Defs
public import Library.Face.Layout

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

The weak system `SysJ` = `SysW` WITHOUT the rigidity (I4): all facts `Layout` hold. A system with several solutions, whose caps may also have overlapping holes, is of this kind.
That: a cap of C0 and any other cap are never < 0 and <= 0 at one cell; the rim of a cap is the set of its VALID zero cells; each cap is known from these cells.

Notes on the statements. No cited theorem, no table.

=== STATEMENTS
* SysJ, layout : A cell is a pair (x,z), x in {0,..,N1} or in a finite set X of further columns (numbers between 0 and N1 that are no integers), z in {0,..,M1}; it stands for the point (x, x^2, z, z^2) of R^4. A cap is a function la (x-c)^2 + mu (z-d)^2 - rho with la, mu, rho > 0; its hole is the set where it is negative. The host construction adds 100 columns, 100 rows and nine kinds of integer caps and gives a 4-polytope `pol`; its vertices are the sides of the two polygons with vertices on the parabola and all caps. A cell is valid if no cap is negative there.
* disj : a cap that is < 0 and a cap that is <= 0 at one cell are equal, or both are caps of the system
* rim0 : Each zero cell of a cap of C0 is valid
* ok_free : a cell outside the box of C1 and in no hole of C0 is valid
* ok1 : a cell of the box at which no cap of the system is negative is valid
-/

/-! # Joint: layout

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Face.J

export PT4.Arith (Good)

end PT4.Face.J

open PT4.Red hiding val aff

open PT4.Red.Int PT4.Arith

namespace PT4.Face.J

/-- the conditions of `PT4.Face.SysW` without the rigidity (I4): holes of different caps may overlap, only valid rim cells count -/
structure SysJ {ι : Type} (N1 M1 : ℕ) (X : Finset ℝ) (C : ι → Ell) : Prop where
  hX : ∀ x ∈ X, 0 < x ∧ x < N1 ∧ ∀ k : ℤ, x ≠ k
  ell : ∀ i, 0 < (C i).la ∧ 0 < (C i).mu
  I1 : ∀ i, ∀ x z : ℝ, (N1 : ℝ) ≤ x ∨ (M1 : ℝ) ≤ z → 0 < (C i).F x z
  prop : ∀ i j, ∀ k : ℝ, (C j).vec = k • (C i).vec → i = j
  I3 : ∀ i, ∀ e : Fin 5 → ℝ, (∀ x ∈ Cols N1 X, ∀ z : ℕ, z ≤ M1 → (C i).F x z = 0 → (∀ j, 0 ≤ (C j).F x z) →
      e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2 = 0) →
    ∃ k : ℝ, ∀ x z : ℝ, e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2 = k * (C i).F x z

section

variable {ι : Type} {N1 M1 : ℕ} {X : Finset ℝ} {C : ι → Ell}

theorem c1_box (hA : SysJ N1 M1 X C) {i : ι} {t r : ℕ} (h : (C i).F (col N1 X t) r ≤ 0) : col N1 X t < N1 ∧ r < M1 := by
  by_contra k
  have : (N1 : ℝ) ≤ col N1 X t ∨ (M1 : ℝ) ≤ (r : ℝ) := by
    by_cases a : (N1 : ℝ) ≤ col N1 X t
    · exact Or.inl a
    · right
      have : ¬ r < M1 := fun b => k ⟨not_le.1 a, b⟩
      exact_mod_cast not_lt.1 this
  exact absurd (hA.I1 i _ _ this) (not_lt.2 h)

/-- a cap that is < 0 and a cap that is <= 0 at one cell are equal, or both are caps of the system -/
theorem disj (hA : SysJ N1 M1 X C) (c c' : Kap ι N1 M1 X) {t : ℕ} (ht : t < nn N1 X) (r : ℕ)
    (h : (cap N1 M1 X C c).F (col N1 X t) r < 0) (h' : (cap N1 M1 X C c').F (col N1 X t) r ≤ 0) : c = c' ∨ ∃ i j, c = .inl i ∧ c' = .inl j := by
  have hg : Good N1 X := hA.hX
  have hc := cell hg ht
  have mix : ∀ (i : ι) (d : {c : Ix0 // c.Ok N1 M1 X.card}), (C i).F (col N1 X t) r ≤ 0 → (cap0 N1 M1 X d.1).F (col N1 X t) r ≤ 0 → False := by
    intro i d a b
    obtain ⟨a1, a2⟩ := c1_box hA a
    have a3 := (lt_iff_xi (col N1 X t) N1).1 (by push_cast; exact a1)
    rcases non_out hc ((c0_signs hg d.2 ht r).2 b) with q | q <;> omega
  rcases c with i | d <;> rcases c' with j | d'
  · exact Or.inr ⟨i, j, rfl, rfl⟩
  · exact (mix i d' h.le h').elim
  · exact (mix j d h' h.le).elim
  · have := sep0 hc ((c0_signs hg d.2 ht r).1 h) ((c0_signs hg d'.2 ht r).2 h')
    rw [Subtype.ext this]; exact Or.inl rfl

theorem rim_ok (_ : SysJ N1 M1 X C) (c : Kap ι N1 M1 X) (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) (h : rim N1 M1 X C c t r) : ok N1 M1 X C t r := h.2

/-- each zero cell of a cap of C0 is valid -/
theorem rim0 (hA : SysJ N1 M1 X C) (d : {c : Ix0 // c.Ok N1 M1 X.card}) (t : ZMod (nn N1 X)) (r : ZMod (mm M1))
    (h : val N1 M1 X C (.inr d) t r = 0) : ok N1 M1 X C t r := by
  intro c'
  by_contra k
  have k := not_le.1 k
  rcases disj hA c' (.inr d) (ZMod.val_lt t) r.val k (le_of_eq h) with e | ⟨i, j, -, e⟩
  · rw [e, h] at k
    exact lt_irrefl _ k
  · exact absurd e (by simp)

theorem rimN (hA : SysJ N1 M1 X C) (d : {c : Ix0 // c.Ok N1 M1 X.card}) {t r : ℕ} (ht : t < nn N1 X) (hr : r < mm M1)
    (h : (cap N1 M1 X C (.inr d)).F (col N1 X t) r = 0) : rim N1 M1 X C (.inr d) (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) := by
  have e : val N1 M1 X C (.inr d) (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) = 0 := by unfold val; rw [vt ht, vr hr]; exact h
  exact ⟨e, rim0 hA d _ _ e⟩

/-- a cell outside the box of C1 and in no hole of C0 is valid -/
theorem ok_free (hA : SysJ N1 M1 X C) {t r : ℕ} (ht : t < nn N1 X) (hr : r < mm M1) (h : N1 + X.card ≤ t ∨ M1 ≤ r)
    (k : ∀ c, ¬ Hol N1 M1 X.card t (xi (col N1 X t)) r c) : ok N1 M1 X C (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) := by
  have hg : Good N1 X := hA.hX
  intro c
  unfold val; rw [vt ht, vr hr]
  rcases c with i | d
  · refine (hA.I1 i _ _ ?_).le
    rcases h with h | h
    · left
      rcases col_cases hg ht with a | a
      · omega
      · rw [a.2.2]
        have : ((N1 + X.card : ℕ) : ℝ) ≤ t := by exact_mod_cast h
        push_cast at this; linarith
    · right; exact_mod_cast h
  · by_contra a
    exact k _ ((c0_signs hg d.2 ht r).1 (not_le.1 a))

theorem ok1' (hA : SysJ N1 M1 X C) {q z : ℕ} (hq : 96 ≤ q ∧ q ≤ 98) (hz : z < M1 ∨ M1 + 34 < z) (hz' : z < mm M1) :
    ok N1 M1 X C ((N1 + q + X.card : ℕ) : ZMod (nn N1 X)) (z : ZMod (mm M1)) := by
  obtain ⟨f1, f2⟩ := free_col (q := q) hA.hX (by omega)
  refine ok_free hA f1 hz' (Or.inl (by omega)) (fun c h => ?_)
  rw [f2] at h
  exact free1 hq hz c (hol_non h)

theorem ok2' (hA : SysJ N1 M1 X C) {q z : ℕ} (hz : M1 ≤ z ∧ z ≤ M1 + 36) (hq : (z % 2 = 0 ∧ (q = 0 ∨ q = 3 ∨ q = 4)) ∨ (z % 2 = 1 ∧ (q = 0 ∨ q = 1 ∨ q = 2))) :
    ok N1 M1 X C ((N1 + q + X.card : ℕ) : ZMod (nn N1 X)) (z : ZMod (mm M1)) := by
  obtain ⟨f1, f2⟩ := free_col (q := q) hA.hX (by omega)
  refine ok_free hA f1 (by simp only [mm]; omega) (Or.inl (by omega)) (fun c h => ?_)
  rw [f2] at h
  exact free2 hz hq c h

theorem row_free (hA : SysJ N1 M1 X C) (r : ZMod (mm M1)) (a b : ZMod (nn N1 X)) : ∃ t, ok N1 M1 X C t r ∧ t ≠ a ∧ t ≠ b := by
  have hr := ZMod.val_lt r
  have e : ((r.val : ℕ) : ZMod (mm M1)) = r := ZMod.natCast_zmod_val r
  have ne : ∀ q q' : ℕ, q ≤ 98 → q' ≤ 98 → q ≠ q' → ((N1 + q + X.card : ℕ) : ZMod (nn N1 X)) ≠ ((N1 + q' + X.card : ℕ) : ZMod (nn N1 X)) := fun q q' h h' h3 =>
    cast_ne (by simp only [nn]; omega) (by simp only [nn]; omega) (by omega)
  rw [← e]
  by_cases h : r.val < M1 ∨ M1 + 34 < r.val
  · exact pick3 (P := fun t => ok N1 M1 X C t _) (ok1' (q := 96) hA (by omega) h hr) (ok1' (q := 97) hA (by omega) h hr) (ok1' (q := 98) hA (by omega) h hr)
      (ne _ _ (by omega) (by omega) (by omega)) (ne _ _ (by omega) (by omega) (by omega)) (ne _ _ (by omega) (by omega) (by omega)) a b
  · rcases Nat.mod_two_eq_zero_or_one r.val with p | p
    · exact pick3 (P := fun t => ok N1 M1 X C t _) (ok2' (q := 0) hA (by omega) (by omega)) (ok2' (q := 3) hA (by omega) (by omega)) (ok2' (q := 4) hA (by omega) (by omega))
        (ne _ _ (by omega) (by omega) (by omega)) (ne _ _ (by omega) (by omega) (by omega)) (ne _ _ (by omega) (by omega) (by omega)) a b
    · exact pick3 (P := fun t => ok N1 M1 X C t _) (ok2' (q := 0) hA (by omega) (by omega)) (ok2' (q := 1) hA (by omega) (by omega)) (ok2' (q := 2) hA (by omega) (by omega))
        (ne _ _ (by omega) (by omega) (by omega)) (ne _ _ (by omega) (by omega) (by omega)) (ne _ _ (by omega) (by omega) (by omega)) a b

theorem col_free (hA : SysJ N1 M1 X C) (t : ZMod (nn N1 X)) (a b : ZMod (mm M1)) : ∃ r, ok N1 M1 X C t r ∧ r ≠ a ∧ r ≠ b := by
  have ht := ZMod.val_lt t
  have hc := cell hA.hX ht
  have e : ((t.val : ℕ) : ZMod (nn N1 X)) = t := ZMod.natCast_zmod_val t
  have ne : ∀ q q' : ℕ, q ≤ 100 → q' ≤ 100 → q ≠ q' → ((M1 + q : ℕ) : ZMod (mm M1)) ≠ ((M1 + q' : ℕ) : ZMod (mm M1)) := fun q q' h h' h3 =>
    cast_ne (by simp only [mm]; omega) (by simp only [mm]; omega) (by omega)
  rw [← e]
  by_cases h : t.val < N1 + X.card ∨ N1 + X.card + 34 < t.val
  · have f : ∀ q, (q = 35 ∨ q = 36 ∨ q = 100) → ok N1 M1 X C (t.val : ZMod (nn N1 X)) ((M1 + q : ℕ) : ZMod (mm M1)) := fun q hq =>
      ok_free hA ht (by simp only [mm]; omega) (Or.inr (by omega)) (free3 hc h (by omega))
    exact pick3 (P := fun r => ok N1 M1 X C _ r) (f 35 (by omega)) (f 36 (by omega)) (f 100 (by omega)) (ne _ _ (by omega) (by omega) (by omega)) (ne _ _ (by omega) (by omega) (by omega))
      (ne _ _ (by omega) (by omega) (by omega)) a b
  · have f : ∀ q, ((t.val % 2 = 0 ∧ (q = 0 ∨ q = 3 ∨ q = 4)) ∨ (t.val % 2 = 1 ∧ (q = 0 ∨ q = 1 ∨ q = 2))) →
        ok N1 M1 X C (t.val : ZMod (nn N1 X)) ((M1 + (60 + q) : ℕ) : ZMod (mm M1)) := fun q hq =>
      ok_free hA ht (by simp only [mm]; omega) (Or.inr (by omega)) (fun c => by rw [← Nat.add_assoc]; exact free4 hc (by omega) hq c)
    rcases Nat.mod_two_eq_zero_or_one t.val with p | p
    · exact pick3 (P := fun r => ok N1 M1 X C _ r) (f 0 (by omega)) (f 3 (by omega)) (f 4 (by omega)) (ne _ _ (by omega) (by omega) (by omega)) (ne _ _ (by omega) (by omega) (by omega))
        (ne _ _ (by omega) (by omega) (by omega)) a b
    · exact pick3 (P := fun r => ok N1 M1 X C _ r) (f 0 (by omega)) (f 1 (by omega)) (f 2 (by omega)) (ne _ _ (by omega) (by omega) (by omega)) (ne _ _ (by omega) (by omega) (by omega))
        (ne _ _ (by omega) (by omega) (by omega)) a b

/-- (H3) -/
theorem connected (hA : SysJ N1 M1 X C) : Conn (ok N1 M1 X C) := by
  intro a b h
  have h1 : ∀ r : ZMod (mm M1), (r.val < M1 ∨ M1 + 34 < r.val) → b r = a ((N1 + 97 + X.card : ℕ) : ZMod (nn N1 X)) := by
    intro r hr
    have := ok1' (q := 97) hA (by omega) hr (ZMod.val_lt r)
    rw [ZMod.natCast_zmod_val] at this
    exact (h _ _ this).symm
  have h2 : ∀ r, b r = a ((N1 + 97 + X.card : ℕ) : ZMod (nn N1 X)) := by
    intro r
    by_cases hr : r.val < M1 ∨ M1 + 34 < r.val
    · exact h1 r hr
    · have k1 := ok2' (q := 0) (z := r.val) hA (by omega) (by omega)
      have k2 := ok2' (q := 0) (z := M1 + 35) hA (by omega) (by omega)
      rw [ZMod.natCast_zmod_val] at k1
      rw [← h _ _ k1, h _ _ k2]
      exact h1 _ (by rw [vr (by simp only [mm]; omega)]; omega)
  refine ⟨_, fun t => ?_, h2⟩
  obtain ⟨r, k, -⟩ := col_free hA t 0 0
  rw [h t r k, h2]

theorem off (hA : SysJ N1 M1 X C) (c : Kap ι N1 M1 X) : ∃ t r, ok N1 M1 X C t r ∧ ¬ rim N1 M1 X C c t r := by
  have hg : Good N1 X := hA.hX
  have hr : M1 + 50 < mm M1 := by simp only [mm]; omega
  obtain ⟨f1, f2⟩ := free_col (q := 97) hg (by omega)
  refine ⟨_, _, ok1' (q := 97) (z := M1 + 50) hA (by omega) (by omega) hr, fun h => ?_⟩
  have h := rimF f1 hr h
  rcases c with i | d
  · have := (c1_box hA (le_of_eq h)).2
    omega
  · have := (c0_signs hg d.2 f1 (M1 + 50)).2 (le_of_eq h)
    rw [f2] at this
    exact free1 (by omega) (by omega) _ this

theorem dom_row (hA : SysJ N1 M1 X C) {z : ℕ} (s : Fin 3) (hd : (Ix0.rdom z s).Ok N1 M1 X.card) :
    Dom (ok N1 M1 X C) (rim N1 M1 X C) (.inr ⟨.rdom z s, hd⟩) ((PR N1 M1 z + 1 + 4 * (s : ℕ) + 2 * (z % 2) + X.card : ℕ) : ZMod (nn N1 X)) (z : ZMod (mm M1)) := by
  have hg : Good N1 X := hA.hX
  have h1 : 1 ≤ z := hd.1
  have h2 : z ≤ M1 + 99 := hd.2
  have hs := s.isLt
  have hP := PR_spec N1 M1 z
  obtain ⟨a, ha⟩ : ∃ a, a = PR N1 M1 z + 1 + 4 * (s : ℕ) + 2 * (z % 2) := ⟨_, rfl⟩
  have ha1 : N1 + 1 ≤ a ∧ a ≤ N1 + 71 := by omega
  have e : ∀ x r, (cap N1 M1 X C (.inr ⟨.rdom z s, hd⟩)).F x r = (x - a) * (x - a - 1) / 2 + (r - z) ^ 2 - 1 := by
    intro x r; simp only [cap, cap0, ← ha, eD, Ell.F]; ring
  have R : ∀ b w : ℕ, N1 ≤ b → b ≤ N1 + 100 → w < mm M1 → ((b : ℝ) - a) * (b - a - 1) / 2 + ((w : ℝ) - z) ^ 2 - 1 = 0 →
      rim N1 M1 X C (.inr ⟨.rdom z s, hd⟩) ((b + X.card : ℕ) : ZMod (nn N1 X)) (w : ZMod (mm M1)) := by
    intro b w hb hb' hw h
    refine rimN hA _ (by simp only [nn]; omega) hw ?_
    rw [col_int hg hb hb', e, h]
  unfold Dom
  rw [← ha, pred_cast h1, succ_cast, succ_cast, show a + X.card + 1 = (a + 1) + X.card by omega]
  have c1 : ((z - 1 : ℕ) : ℝ) = z - 1 := by rw [Nat.cast_sub h1, Nat.cast_one]
  have r1 := R a (z - 1) (by omega) (by omega) (by simp only [mm]; omega) (by rw [c1]; ring)
  have r2 := R (a + 1) (z - 1) (by omega) (by omega) (by simp only [mm]; omega) (by rw [c1]; push_cast; ring)
  have r3 := R a (z + 1) (by omega) (by omega) (by simp only [mm]; omega) (by push_cast; ring)
  have r4 := R (a + 1) (z + 1) (by omega) (by omega) (by simp only [mm]; omega) (by push_cast; ring)
  have r5 := R (a + 2) z (by omega) (by omega) (by simp only [mm]; omega) (by push_cast; ring)
  exact ⟨⟨rim_ok hA _ _ _ r1, rim_ok hA _ _ _ r2, rim_ok hA _ _ _ r3, rim_ok hA _ _ _ r4⟩, ⟨r1, r2, r3, r4⟩, _, rim_ok hA _ _ _ r5, r5,
    cast_ne (by simp only [nn]; omega) (by simp only [nn]; omega) (by omega), cast_ne (by simp only [nn]; omega) (by simp only [nn]; omega) (by omega)⟩

theorem dom_col (hA : SysJ N1 M1 X C) {t : ℕ} (s : Fin 3) (hd : (Ix0.cdom t s).Ok N1 M1 X.card) :
    Dom (fun r t => ok N1 M1 X C t r) (fun c r t => rim N1 M1 X C c t r) (.inr ⟨.cdom t s, hd⟩)
      ((PC (N1 + X.card) M1 t + 1 + 4 * (s : ℕ) + 2 * (t % 2) : ℕ) : ZMod (mm M1)) (t : ZMod (nn N1 X)) := by
  have hg : Good N1 X := hA.hX
  have h1 : 1 ≤ t := hd.1
  have h2 : t ≤ N1 + X.card + 99 := hd.2
  have hs := s.isLt
  have hP := PC_spec (N1 + X.card) M1 t
  obtain ⟨a, ha⟩ : ∃ a, a = PC (N1 + X.card) M1 t + 1 + 4 * (s : ℕ) + 2 * (t % 2) := ⟨_, rfl⟩
  have ha1 : M1 + 1 ≤ a ∧ a ≤ M1 + 71 := by omega
  have m1 := col_mono hg (by omega : t - 1 < t) (by simp only [nn]; omega)
  have m2 := col_mono hg (by omega : t < t + 1) (by simp only [nn]; omega)
  have e : ∀ x r, (cap N1 M1 X C (.inr ⟨.cdom t s, hd⟩)).F x r = (x - col N1 X (t - 1)) * (x - col N1 X (t + 1)) /
      ((col N1 X t - col N1 X (t - 1)) * (col N1 X (t + 1) - col N1 X t)) + (r - a) * (r - a - 1) / 2 := by
    intro x r; simp only [cap, cap0, ← ha]; exact eC_F m1 m2 _ _ _
  have R : ∀ u w : ℕ, u < nn N1 X → w < mm M1 → (cap N1 M1 X C (.inr ⟨.cdom t s, hd⟩)).F (col N1 X u) w = 0 →
      rim N1 M1 X C (.inr ⟨.cdom t s, hd⟩) (u : ZMod (nn N1 X)) (w : ZMod (mm M1)) := fun u w hu hw h => rimN hA _ hu hw h
  have r1 := R (t - 1) a (by simp only [nn]; omega) (by simp only [mm]; omega) (by rw [e]; ring)
  have r2 := R (t - 1) (a + 1) (by simp only [nn]; omega) (by simp only [mm]; omega) (by rw [e]; push_cast; ring)
  have r3 := R (t + 1) a (by simp only [nn]; omega) (by simp only [mm]; omega) (by rw [e]; ring)
  have r4 := R (t + 1) (a + 1) (by simp only [nn]; omega) (by simp only [mm]; omega) (by rw [e]; push_cast; ring)
  have r5 := R t (a + 2) (by simp only [nn]; omega) (by simp only [mm]; omega) (by
    rw [e]
    have d1 : col N1 X t - col N1 X (t - 1) ≠ 0 := by linarith
    have d2 : col N1 X (t + 1) - col N1 X t ≠ 0 := by linarith
    push_cast; field_simp; ring)
  unfold Dom
  rw [← ha, pred_cast h1, succ_cast, succ_cast]
  exact ⟨⟨rim_ok hA _ _ _ r1, rim_ok hA _ _ _ r2, rim_ok hA _ _ _ r3, rim_ok hA _ _ _ r4⟩, ⟨r1, r2, r3, r4⟩, _, rim_ok hA _ _ _ r5, r5,
    cast_ne (by simp only [mm]; omega) (by simp only [mm]; omega) (by omega), cast_ne (by simp only [mm]; omega) (by simp only [mm]; omega) (by omega)⟩

theorem three_row (hA : SysJ N1 M1 X C) (r : ZMod (mm M1)) (h1 : 1 ≤ r.val) (h2 : r.val ≤ M1 + 99) : Three (ok N1 M1 X C) (rim N1 M1 X C) r := by
  have e : ((r.val : ℕ) : ZMod (mm M1)) = r := ZMod.natCast_zmod_val r
  have hP := PR_spec N1 M1 r.val
  rw [← e]
  refine ⟨_, _, _, _, _, _, dom_row hA 0 ⟨h1, h2⟩, dom_row hA 1 ⟨h1, h2⟩, dom_row hA 2 ⟨h1, h2⟩, ?_, ?_, ?_⟩ <;>
    exact apart (by simp only [nn, Fin.val_zero, Fin.val_one, Fin.val_two]; omega) (by simp only [nn, Fin.val_zero, Fin.val_one, Fin.val_two]; omega)
      (by simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; omega)

theorem three_col (hA : SysJ N1 M1 X C) (t : ZMod (nn N1 X)) (h1 : 1 ≤ t.val) (h2 : t.val ≤ N1 + X.card + 99) :
    Three (fun r t => ok N1 M1 X C t r) (fun c r t => rim N1 M1 X C c t r) t := by
  have e : ((t.val : ℕ) : ZMod (nn N1 X)) = t := ZMod.natCast_zmod_val t
  have hP := PC_spec (N1 + X.card) M1 t.val
  rw [← e]
  refine ⟨_, _, _, _, _, _, dom_col hA 0 ⟨h1, h2⟩, dom_col hA 1 ⟨h1, h2⟩, dom_col hA 2 ⟨h1, h2⟩, ?_, ?_, ?_⟩ <;>
    exact apart (by simp only [mm, Fin.val_zero, Fin.val_one, Fin.val_two]; omega) (by simp only [mm, Fin.val_zero, Fin.val_one, Fin.val_two]; omega)
      (by simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; omega)

/-- a cell of the box at which no cap of the system is negative is valid -/
theorem ok1 (hA : SysJ N1 M1 X C) (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) (ht : col N1 X t.val ∈ Cols N1 X) (hr : r.val ≤ M1)
    (h : ∀ i, 0 ≤ (C i).F (col N1 X t.val) (r.val : ℝ)) : ok N1 M1 X C t r := by
  intro c
  rcases c with i | d
  · exact h i
  · by_contra k
    have hg : Good N1 X := hA.hX
    have k1 := (c0_signs hg d.2 (ZMod.val_lt t) r.val).1 (not_le.1 k)
    have k2 := hol_out (cell hg (ZMod.val_lt t)) k1
    have k3 : col N1 X t.val ≤ ((N1 : ℤ) : ℝ) := by
      rcases ht with a | ⟨a, a1, a2⟩
      · exact (hg _ a).2.1.le
      · rw [a2]; exact_mod_cast a1
    have k4 := (le_iff_xi _ _).1 k3
    omega

theorem kernel (hA : SysJ N1 M1 X C) (c : Kap ι N1 M1 X) (e : Fin 5 → ℝ) (h : ∀ t r, rim N1 M1 X C c t r → TT N1 M1 X t r e = 0) :
    ∃ k : ℝ, e = k • (cap N1 M1 X C c).vec := by
  have hg : Good N1 X := hA.hX
  have H : ∀ x ∈ Cols (N1 + 100) X, ∀ w : ℕ, w < mm M1 → (cap N1 M1 X C c).F x w = 0 →
      (∀ t : ZMod (nn N1 X), col N1 X t.val = x → ok N1 M1 X C t (w : ZMod (mm M1))) → e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * (w : ℝ) + e 4 * (w : ℝ) ^ 2 = 0 := by
    intro x hx w hw hF hv
    obtain ⟨t, ht, rfl⟩ := col_surj hg hx
    have := h (t : ZMod (nn N1 X)) (w : ZMod (mm M1)) ⟨by unfold val; rw [vt ht, vr hw]; exact hF, hv _ (by rw [vt ht])⟩
    unfold TT at this
    rw [vt ht, vr hw] at this
    simp only [PT4.Red.T, pt] at this
    linarith
  have I : ∀ a : ℕ, a ≤ N1 + 100 → (a : ℝ) ∈ Cols (N1 + 100) X := fun a ha => Or.inr ⟨a, ha, rfl⟩
  rcases c with i | ⟨d, hd⟩
  · obtain ⟨k, hk⟩ := hA.I3 i e (fun x hx z hz hF hV => by
      have hx' : x ∈ Cols (N1 + 100) X := by
        rcases hx with a | ⟨a, a1, a2⟩
        · exact Or.inl a
        · exact Or.inr ⟨a, by omega, a2⟩
      have hz' : z < mm M1 := by simp only [mm]; omega
      exact H x hx' z hz' hF (fun t e => ok1 hA t _ (by rw [e]; exact hx) (by rw [vr hz']; exact hz) (by rw [e, vr hz']; exact hV)))
    refine ⟨k, ?_⟩
    simp only [Ell.F] at hk
    have k0 := hk 0 0
    have k1 := hk 1 0
    have k2 := hk (-1) 0
    have k3 := hk 0 1
    have k4 := hk 0 (-1)
    ext j
    fin_cases j
    · show e 0 = k * ((C i).la * (C i).c ^ 2 + (C i).mu * (C i).d ^ 2 - (C i).rho); linear_combination k0
    · show e 1 = k * (-2 * (C i).la * (C i).c); linear_combination (k1 - k2) / 2
    · show e 2 = k * (C i).la; linear_combination (k1 + k2) / 2 - k0
    · show e 3 = k * (-2 * (C i).mu * (C i).d); linear_combination (k3 - k4) / 2
    · show e 4 = k * (C i).mu; linear_combination (k3 + k4) / 2 - k0
  · have H0 : ∀ x ∈ Cols (N1 + 100) X, ∀ w : ℕ, w < mm M1 → (cap0 N1 M1 X d).F x w = 0 → e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * (w : ℝ) + e 4 * (w : ℝ) ^ 2 = 0 :=
      fun x hx w hw hF => H x hx w hw hF fun t et => rim0 hA ⟨d, hd⟩ t _ (by unfold val; rw [et, vr hw]; exact hF)
    have G : ∀ (x1 x2 x3 : ℝ) (z1 z3 z4 : ℕ), x1 ∈ Cols (N1 + 100) X → x2 ∈ Cols (N1 + 100) X → x3 ∈ Cols (N1 + 100) X → z1 < mm M1 → z3 < mm M1 → z4 < mm M1 →
        (cap0 N1 M1 X d).mu ≠ 0 → x1 ≠ x2 → (z3 : ℝ) ≠ z4 → x1 + x2 = 2 * (cap0 N1 M1 X d).c → (z3 : ℝ) + z4 = 2 * (cap0 N1 M1 X d).d →
        (x1 - (cap0 N1 M1 X d).c) ^ 2 ≠ (x3 - (cap0 N1 M1 X d).c) ^ 2 →
        (cap0 N1 M1 X d).F x1 z1 = 0 → (cap0 N1 M1 X d).F x2 z1 = 0 → (cap0 N1 M1 X d).F x3 z3 = 0 → (cap0 N1 M1 X d).F x3 z4 = 0 → ∃ k : ℝ, e = k • (cap0 N1 M1 X d).vec := by
      intro x1 x2 x3 z1 z3 z4 h1 h2 h3 h4 h5 h6 hm hx hz sx sz ne f1 f2 f3 f4
      exact kerG hm hx hz sx sz ne f1 f3 (H0 _ h1 _ h4 f1) (H0 _ h2 _ h4 f2) (H0 _ h3 _ h5 f3) (H0 _ h3 _ h6 f4)
    show ∃ k : ℝ, e = k • (cap0 N1 M1 X d).vec
    cases d with
    | rdom z s =>
      simp only [Ix0.Ok] at hd
      have hs := s.isLt
      have hP := PR_spec N1 M1 z
      obtain ⟨a, ha⟩ : ∃ a, a = PR N1 M1 z + 1 + 4 * (s : ℕ) + 2 * (z % 2) := ⟨_, rfl⟩
      have c1 : ((z - 1 : ℕ) : ℝ) = z - 1 := by rw [Nat.cast_sub hd.1, Nat.cast_one]
      have c2 : ((a - 1 : ℕ) : ℝ) = a - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      refine G ((a - 1 : ℕ) : ℝ) ((a + 2 : ℕ) : ℝ) (a : ℝ) z (z + 1) (z - 1) (I _ (by omega)) (I _ (by omega)) (I _ (by omega)) (by simp only [mm]; omega) (by simp only [mm]; omega) (by simp only [mm]; omega)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [cap0, ← ha, eD, Ell.F, c1, c2]) <;> (try push_cast) <;> first | (intro h; linarith) | ring1 | (intro h; ring_nf at h; norm_num at h)
    | rD j =>
      simp only [Ix0.Ok] at hd
      have hP := PR_spec N1 M1 j
      obtain ⟨a, ha⟩ : ∃ a, a = PR N1 M1 j + 15 + 3 * (j % 3) := ⟨_, rfl⟩
      have c1 : ((j - 1 : ℕ) : ℝ) = j - 1 := by rw [Nat.cast_sub hd.1, Nat.cast_one]
      have c2 : ((a - 1 : ℕ) : ℝ) = a - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      refine G ((a - 1 : ℕ) : ℝ) ((a + 1 : ℕ) : ℝ) (a : ℝ) j (j + 2) (j - 1) (I _ (by omega)) (I _ (by omega)) (I _ (by omega)) (by simp only [mm]; omega) (by simp only [mm]; omega) (by simp only [mm]; omega)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [cap0, ← ha, eD', Ell.F, c1, c2]) <;> (try push_cast) <;> first | (intro h; linarith) | ring1 | (intro h; ring_nf at h; norm_num at h)
    | rX j =>
      simp only [Ix0.Ok] at hd
      have hP := PR_spec N1 M1 j
      obtain ⟨a, ha⟩ : ∃ a, a = PR N1 M1 j + 24 + 3 * (j % 4) := ⟨_, rfl⟩
      have c1 : ((j - 2 : ℕ) : ℝ) = j - 2 := by rw [Nat.cast_sub hd.1, Nat.cast_two]
      have c2 : ((a - 1 : ℕ) : ℝ) = a - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      refine G ((a - 1 : ℕ) : ℝ) ((a + 1 : ℕ) : ℝ) (a : ℝ) (j + 1) (j + 2) (j - 2) (I _ (by omega)) (I _ (by omega)) (I _ (by omega)) (by simp only [mm]; omega) (by simp only [mm]; omega) (by simp only [mm]; omega)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [cap0, ← ha, eX', Ell.F, c1, c2]) <;> (try push_cast) <;> first | (intro h; linarith) | ring1 | (intro h; ring_nf at h; norm_num at h)
    | cdom t s =>
      simp only [Ix0.Ok] at hd
      have hs := s.isLt
      have hP := PC_spec (N1 + X.card) M1 t
      obtain ⟨a, ha⟩ : ∃ a, a = PC (N1 + X.card) M1 t + 1 + 4 * (s : ℕ) + 2 * (t % 2) := ⟨_, rfl⟩
      have m1 := col_mono hg (by omega : t - 1 < t) (by simp only [nn]; omega)
      have m2 := col_mono hg (by omega : t < t + 1) (by simp only [nn]; omega)
      have d1 : col N1 X t - col N1 X (t - 1) ≠ 0 := by linarith
      have d2 : col N1 X (t + 1) - col N1 X t ≠ 0 := by linarith
      have c1 : ((a - 1 : ℕ) : ℝ) = a - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      refine G (col N1 X (t - 1)) (col N1 X (t + 1)) (col N1 X t) a (a + 2) (a - 1) (col_mem hg (by simp only [nn]; omega)) (col_mem hg (by simp only [nn]; omega)) (col_mem hg (by simp only [nn]; omega))
        (by simp only [mm]; omega) (by simp only [mm]; omega) (by simp only [mm]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [cap0, ← ha])
      · norm_num [eC]
      · intro h; linarith
      · rw [c1]; push_cast; intro h; linarith
      · simp only [eC]; ring
      · rw [c1]; simp only [eC]; push_cast; ring
      · simp only [eC]
        intro h
        have : (col N1 X t - col N1 X (t - 1)) * (col N1 X (t + 1) - col N1 X t) = 0 := by linear_combination h
        rcases mul_eq_zero.1 this with h | h
        · exact d1 h
        · exact d2 h
      · rw [eC_F m1 m2]; ring
      · rw [eC_F m1 m2]; ring
      · rw [eC_F m1 m2]; push_cast; field_simp; ring
      · rw [eC_F m1 m2, c1]; field_simp; ring
    | cD i =>
      simp only [Ix0.Ok] at hd
      have hP := PC_spec N1 M1 i
      obtain ⟨a, ha⟩ : ∃ a, a = PC N1 M1 i + 15 + 3 * (i % 3) := ⟨_, rfl⟩
      have c1 : ((i - 1 : ℕ) : ℝ) = i - 1 := by rw [Nat.cast_sub hd.1, Nat.cast_one]
      have c2 : ((a - 1 : ℕ) : ℝ) = a - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      refine G ((i - 1 : ℕ) : ℝ) ((i + 2 : ℕ) : ℝ) (i : ℝ) a (a + 1) (a - 1) (I _ (by omega)) (I _ (by omega)) (I _ (by omega)) (by simp only [mm]; omega) (by simp only [mm]; omega) (by simp only [mm]; omega)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [cap0, ← ha, eD, Ell.F, c1, c2]) <;> (try push_cast) <;> first | (intro h; linarith) | ring1 | (intro h; ring_nf at h; norm_num at h)
    | cX i =>
      simp only [Ix0.Ok] at hd
      have hP := PC_spec N1 M1 i
      obtain ⟨a, ha⟩ : ∃ a, a = PC N1 M1 i + 24 + 3 * (i % 4) := ⟨_, rfl⟩
      have c1 : ((i - 2 : ℕ) : ℝ) = i - 2 := by rw [Nat.cast_sub hd.1, Nat.cast_two]
      have c2 : ((a - 1 : ℕ) : ℝ) = a - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      refine G ((i - 2 : ℕ) : ℝ) ((i + 2 : ℕ) : ℝ) ((i + 1 : ℕ) : ℝ) a (a + 1) (a - 1) (I _ (by omega)) (I _ (by omega)) (I _ (by omega)) (by simp only [mm]; omega) (by simp only [mm]; omega) (by simp only [mm]; omega)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [cap0, ← ha, eX, Ell.F, c1, c2]) <;> (try push_cast) <;> first | (intro h; linarith) | ring1 | (intro h; ring_nf at h; norm_num at h)
    | L1 =>
      refine G ((N1 + 39 : ℕ) : ℝ) ((N1 + 41 : ℕ) : ℝ) ((N1 + 40 : ℕ) : ℝ) (M1 + 52) (M1 + 53) (M1 + 37) (I _ (by omega)) (I _ (by omega)) (I _ (by omega)) (by simp only [mm]; omega) (by simp only [mm]; omega)
        (by simp only [mm]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [cap0, Ell.F]) <;> (try push_cast) <;> first | (intro h; linarith) | ring1 | (intro h; ring_nf at h; norm_num at h)
    | L2 =>
      refine G ((N1 + 46 : ℕ) : ℝ) ((N1 + 50 : ℕ) : ℝ) ((N1 + 48 : ℕ) : ℝ) (M1 + 52) (M1 + 53) (M1 + 37) (I _ (by omega)) (I _ (by omega)) (I _ (by omega)) (by simp only [mm]; omega) (by simp only [mm]; omega)
        (by simp only [mm]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [cap0, Ell.F]) <;> (try push_cast) <;> first | (intro h; linarith) | ring1 | (intro h; ring_nf at h; norm_num at h)
    | L3 =>
      refine G ((N1 + 39 : ℕ) : ℝ) ((N1 + 55 : ℕ) : ℝ) ((N1 + 54 : ℕ) : ℝ) (M1 + 56) (M1 + 57) (M1 + 55) (I _ (by omega)) (I _ (by omega)) (I _ (by omega)) (by simp only [mm]; omega) (by simp only [mm]; omega)
        (by simp only [mm]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [cap0, Ell.F]) <;> (try push_cast) <;> first | (intro h; linarith) | ring1 | (intro h; ring_nf at h; norm_num at h)

/-- All facts of `Layout` hold for each arithmetic system. -/
theorem layout (hA : SysJ N1 M1 X C) : Layout N1 M1 X C where
  mono := fun _ _ h h' => col_mono hA.hX h h'
  mem := fun _ h => col_mem hA.hX h
  surj := fun _ h => col_surj hA.hX h
  rim0 := rim0 hA
  off := off hA
  row := row_free hA
  colu := col_free hA
  dom := ⟨((mm M1 - 1 : ℕ) : ZMod (mm M1)), fun j h0 h1 _ => by
    have := middle (n := mm M1) (by simp only [mm]; omega) j h0 h1
    exact three_row hA j this.1 (by simp only [mm] at this ⊢; omega)⟩
  dom' := ⟨((nn N1 X - 1 : ℕ) : ZMod (nn N1 X)), fun j h0 h1 _ => by
    have := middle (n := nn N1 X) (by simp only [nn]; omega) j h0 h1
    exact three_col hA j this.1 (by simp only [nn] at this ⊢; omega)⟩
  conn := connected hA
  ker := kernel hA
  ok1 := ok1 hA
  capD := by
    intro i h1 h2
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
    have hP := PC_spec N1 M1 n
    obtain ⟨a, ha⟩ : ∃ a, a = PC N1 M1 n + 15 + 3 * (n % 3) := ⟨_, rfl⟩
    refine ⟨a, by omega, by omega, ⟨.cD n, by simp only [Ix0.Ok]; omega⟩, ?_⟩
    simp only [rimD, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, cap0, ← ha, eD, Ell.F]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  capX := by
    intro i h1 h2
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
    have hP := PC_spec N1 M1 n
    obtain ⟨a, ha⟩ : ∃ a, a = PC N1 M1 n + 24 + 3 * (n % 4) := ⟨_, rfl⟩
    refine ⟨a, by omega, by omega, ⟨.cX n, by simp only [Ix0.Ok]; omega⟩, ?_⟩
    simp only [rimX, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, cap0, ← ha, eX, Ell.F]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  capD' := by
    intro i h1 h2
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
    have hP := PR_spec N1 M1 n
    obtain ⟨a, ha⟩ : ∃ a, a = PR N1 M1 n + 15 + 3 * (n % 3) := ⟨_, rfl⟩
    refine ⟨a, by omega, by omega, ⟨.rD n, by simp only [Ix0.Ok]; omega⟩, ?_⟩
    simp only [rimD', List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, cap0, ← ha, eD', Ell.F]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  capX' := by
    intro i h1 h2
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
    have hP := PR_spec N1 M1 n
    obtain ⟨a, ha⟩ : ∃ a, a = PR N1 M1 n + 24 + 3 * (n % 4) := ⟨_, rfl⟩
    refine ⟨a, by omega, by omega, ⟨.rX n, by simp only [Ix0.Ok]; omega⟩, ?_⟩
    simp only [rimX', List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, cap0, ← ha, eX', Ell.F]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  capL1 := by
    refine ⟨⟨.L1, trivial⟩, ?_⟩
    simp only [rimL1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, cap0, Ell.F]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  capL2 := by
    refine ⟨⟨.L2, trivial⟩, ?_⟩
    simp only [rimL2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, cap0, Ell.F]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  capL3 := by
    refine ⟨⟨.L3, trivial⟩, ?_⟩
    simp only [rimL3, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, cap0, Ell.F]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

end

end PT4.Face.J
