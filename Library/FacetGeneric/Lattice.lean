/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetK.Loc
public import Library.Joint.Lattice

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
ONE LATTICE FOR HOSTS WHOSE WINDOW MOVES. Two grids with caps E (holes of different caps are not neighbours, equal signs) contain a box of columns and rows at the same numbers; the columns of the box are different in the two grids. Further caps w (window caps, any overlaps) have their holes in the box. If the windows (sides of the box and caps w) have the same zero sets of forms >= 0, then so have the two whole systems (sides of the grid, caps E, caps w).
By `cone_ind` it is enough to treat a form k T(p,q) whose zeros span a hyperplane. (1) A cap w_k is 0 at (p,q). Then p and q lie strictly under the closing chords of the box (`strict`), all caps E are > 0 there, and all sides of the grid that are no sides of the box are > 0. So all zeros are those of the window, and the second window has a point with the same zeros, for which the same is true.
(2) All w_k are > 0 at (p,q) and some cap E_c is 0. The lattice lemma for E alone gives a form c T(p',q') of the second grid with the same zeros. E'_c is 0 there, so all w'_k are > 0 there by (1). (3) All caps are > 0 at (p,q). Then (p,q) is a cell (`extreme`), and the cell with the same numbers serves.

Notes on the statements. Nothing is assumed on neighbours or overlaps of the caps w. No cited theorem, no table.

=== STATEMENTS
* Emb, win_lattice : Two grids with caps whose holes are not neighbours contain a box of columns and rows at the same numbers; the columns of the box may be different in the two grids. Further caps have their holes in the box and may overlap (`Emb`). If the two windows (the sides of the box and the further caps) have the same zero sets of non-negative forms, then so have the two whole systems (`win_lattice`).
* pg_ell_pos : a cap that is > 0 at the points of a list is > 0 on its polygon
* strictA : a point (p,q) of the box where w <= 0 is strictly under the closing chord of the columns
* pos : The caps E are > 0 in the box
* out_side : a side of a long list that is no side of a sublist is > 0 at the points of the polygon of the sublist that are under its closing chord
* region : Where a window cap is <= 0
* out : The window caps are > 0 at each cell outside of the box
* gv_E : The forms of the whole system from those of E and w
* sides : The values at a point of the box in terms of the window: the same zeros and signs for the box sides
* span0 : a form that is 0 on the sides of the grid is 0
* bare : Two lists of increasing columns alone are a grid
-/

/-! # Facet generic: lattice

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Fb

export PT4.Red (T)

end PT4.Fb

open Module PT4.Red PT4.Arith PT4.Cls

open PT4.Fk (Bd T_ell pg_ell pg_sq pg_sub)

namespace PT4.Fb

/-- a grid with caps E, a box in it, and window caps w -/
structure Emb {κ1 κ2 : Type} (n m nb mb t0 r0 : ℕ) (f g fb gb : ℕ → ℝ) (E : κ1 → Ell) (w : κ2 → Ell) : Prop where
  G : Grid n m f g E
  t1 : 0 < t0
  t2 : t0 + nb < n
  r1 : 0 < r0
  r2 : r0 + mb < m
  ef : ∀ t < nb, f (t0 + t) = fb t
  eg : ∀ r < mb, g (r0 + r) = gb r
  bd : ∀ k, Bd nb mb fb gb (w k)
  bA : ∀ k, ∀ r < mb, 0 < (w k).F (fb 0) (gb r) ∧ 0 < (w k).F (fb (nb - 1)) (gb r)
  bB : ∀ k, ∀ t < nb, 0 < (w k).F (fb t) (gb 0) ∧ 0 < (w k).F (fb t) (gb (mb - 1))
  free : ∀ c, ∀ t r, t < nb → r < mb → 0 < (E c).F (fb t) (gb r)

section

variable {κ1 κ2 : Type} {n m nb mb t0 r0 : ℕ} {f g fb gb : ℕ → ℝ} {E : κ1 → Ell} {w : κ2 → Ell} {p q : ℝ × ℝ}

/-- a cap that is > 0 at the points of a list is > 0 on its polygon -/
theorem pg_ell_pos {n : ℕ} {f : ℕ → ℝ} (hf : Inc1 n f) (hn : 3 ≤ n) {p : ℝ × ℝ} (h : PG n f p) {l c r : ℝ} (hl : 0 ≤ l) (ha : ∀ t < n, 0 < l * (f t - c) ^ 2 + r) : 0 < l * (p.2 - 2 * c * p.1 + c ^ 2) + r := by
  obtain ⟨t, a, ht, a0, a1, e1, e2⟩ := pg_chord hf hn h
  have b0 := ha t (by omega)
  have b1 := ha (t + 1) ht
  have k := mul_le_mul_of_nonneg_left e2 hl
  have k1 := PT4.Cls.J.cvx a0 a1 b0 b1
  have : (1 - a) * (l * (f t - c) ^ 2 + r) + a * (l * (f (t + 1) - c) ^ 2 + r) = l * ((1 - a) * f t ^ 2 + a * f (t + 1) ^ 2) - 2 * l * c * p.1 + l * c ^ 2 + r := by rw [e1]; ring
  linarith

/-- a point (p,q) of the box where w <= 0 is strictly under the closing chord of the columns -/
theorem Emb.strictA (H : Emb n m nb mb t0 r0 f g fb gb E w) (k : κ2) (hp : PG nb fb p) (hq : PG mb gb q) (h : T p q (w k).vec ≤ 0) : 0 < sv nb fb (nb - 1) p := by
  have B := H.bd k
  have hn := B.hn
  refine lt_of_le_of_ne (hp _ (by omega)) fun e => absurd h (not_le.2 ?_)
  obtain ⟨b0, b1⟩ := pg_box B.hf hn hp
  rw [sv_cl (by omega)] at e
  have m0 := B.hf 0 (nb - 1) (by omega) (by omega)
  have at0 : ∀ x, (x = fb 0 ∨ x = fb (nb - 1)) → 0 < T (pt x) q (w k).vec := by
    intro x hx
    rw [T_ell]
    have := pg_ell_pos B.hg B.hm hq (l := (w k).mu) (c := (w k).d) (r := (w k).la * (x - (w k).c) ^ 2 - (w k).rho) B.mu.le fun r hr => by
      have := H.bA k r hr
      simp only [Ell.F] at this
      rcases hx with rfl | rfl
      · linarith [this.1]
      · linarith [this.2]
    show 0 < (w k).la * (x ^ 2 - 2 * (w k).c * x + (w k).c ^ 2) + _ - _
    linarith
  rcases mx_eq m0 b0 b1 (by linarith) with r | r | ⟨θ, h0, h1, r⟩
  · rw [r]; exact at0 _ (Or.inl rfl)
  · rw [r]; exact at0 _ (Or.inr rfl)
  · have := add_pos (mul_pos (sub_pos.2 h1) (at0 _ (Or.inl rfl))) (mul_pos h0 (at0 _ (Or.inr rfl)))
    rw [r]
    simp only [T, mx] at this ⊢
    linarith

theorem Emb.strictB (H : Emb n m nb mb t0 r0 f g fb gb E w) (k : κ2) (hp : PG nb fb p) (hq : PG mb gb q) (h : T p q (w k).vec ≤ 0) : 0 < sv mb gb (mb - 1) q := by
  have B := H.bd k
  have hm := B.hm
  refine lt_of_le_of_ne (hq _ (by omega)) fun e => absurd h (not_le.2 ?_)
  obtain ⟨b0, b1⟩ := pg_box B.hg hm hq
  rw [sv_cl (by omega)] at e
  have m0 := B.hg 0 (mb - 1) (by omega) (by omega)
  have at0 : ∀ z, (z = gb 0 ∨ z = gb (mb - 1)) → 0 < T p (pt z) (w k).vec := by
    intro z hz
    rw [T_ell]
    have := pg_ell_pos B.hf B.hn hp (l := (w k).la) (c := (w k).c) (r := (w k).mu * (z - (w k).d) ^ 2 - (w k).rho) B.la.le fun t ht => by
      have := H.bB k t ht
      simp only [Ell.F] at this
      rcases hz with rfl | rfl
      · linarith [this.1]
      · linarith [this.2]
    show 0 < _ + (w k).mu * (z ^ 2 - 2 * (w k).d * z + (w k).d ^ 2) - _
    linarith
  rcases mx_eq m0 b0 b1 (by linarith) with r | r | ⟨θ, h0, h1, r⟩
  · rw [r]; exact at0 _ (Or.inl rfl)
  · rw [r]; exact at0 _ (Or.inr rfl)
  · have := add_pos (mul_pos (sub_pos.2 h1) (at0 _ (Or.inl rfl))) (mul_pos h0 (at0 _ (Or.inr rfl)))
    rw [r]
    simp only [T, mx] at this ⊢
    linarith

/-- the caps E are > 0 in the box -/
theorem Emb.pos (H : Emb n m nb mb t0 r0 f g fb gb E w) (hf : Inc1 nb fb) (hn : 3 ≤ nb) (hg : Inc1 mb gb) (hm : 3 ≤ mb) (c : κ1) (hp : PG nb fb p) (hq : PG mb gb q) : 0 < T p q (E c).vec := by
  obtain ⟨t, a, ht, a0, a1, e1, e2⟩ := pg_chord hf hn hp
  obtain ⟨r, b, hr, b0, b1, d1, d2⟩ := pg_chord hg hm hq
  exact PT4.Cls.J.mean_pos (E c) (H.G.pos c).1.le (H.G.pos c).2.le e1 e2 d1 d2 a0 a1 b0 b1 (H.free c _ _ (by omega) (by omega)) (H.free c _ _ ht (by omega)) (H.free c _ _ (by omega) hr) (H.free c _ _ ht hr)

/-- a side of a long list that is no side of a sublist is > 0 at the points of the polygon of the sublist that are under its closing chord -/
theorem out_side {n nb t0 : ℕ} {f fb : ℕ → ℝ} (hf : Inc1 n f) (hb : Inc1 nb fb) (hn : 3 ≤ nb) (t1 : 0 < t0) (t2 : t0 + nb < n) (ef : ∀ t < nb, f (t0 + t) = fb t) {p : ℝ × ℝ} (hp : PG nb fb p) (hc : 0 < sv nb fb (nb - 1) p)
    {i : ℕ} (hi : i < n) (h : ¬ (t0 ≤ i ∧ i + 1 < t0 + nb)) : 0 < sv n f i p := by
  obtain ⟨b0, b1⟩ := pg_box hb hn hp
  rw [sv_cl (by omega)] at hc
  have sq := pg_sq hb hn hp
  have s0 : fb 0 < p.1 := lt_of_le_of_ne b0 fun e => by rw [← e] at hc sq; nlinarith
  have s1 : p.1 < fb (nb - 1) := lt_of_le_of_ne b1 fun e => by rw [e] at hc sq; nlinarith
  have f0 : f t0 = fb 0 := by have := ef 0 (by omega); rwa [add_zero] at this
  have f1 : f (t0 + (nb - 1)) = fb (nb - 1) := ef _ (by omega)
  by_cases k : i + 1 < n
  · rw [sv_reg k]
    have m := hf i (i + 1) (by omega) k
    by_cases l : i + 1 ≤ t0
    · have a1 : f (i + 1) ≤ fb 0 := by
        rw [← f0]
        rcases l.lt_or_eq with q | q
        · exact (hf _ _ q (by omega)).le
        · rw [q]
      have := mul_pos (by linarith : 0 < p.1 - f i) (by linarith : 0 < p.1 - f (i + 1))
      linarith
    · have a1 : fb (nb - 1) ≤ f i := by
        rw [← f1]
        rcases (by omega : t0 + (nb - 1) ≤ i).lt_or_eq with q | q
        · exact (hf _ _ q (by omega)).le
        · rw [q]
      have := mul_pos (by linarith : 0 < f i - p.1) (by linarith : 0 < f (i + 1) - p.1)
      linarith
  · rw [sv_cl k]
    obtain rfl : i = n - 1 := by omega
    have a1 : f 0 < fb 0 := by rw [← f0]; exact hf _ _ t1 (by omega)
    have a2 : fb (nb - 1) < f (n - 1) := by rw [← f1]; exact hf _ _ (by omega) (by omega)
    have h1 := mul_pos (sub_pos.2 s0) (sub_pos.2 a2)
    have h2 := mul_pos (sub_pos.2 a1) (sub_pos.2 (s1.trans a2))
    have h3 := mul_pos (sub_pos.2 a1) (sub_pos.2 a2)
    nlinarith

/-- where a window cap is <= 0 -/
theorem Emb.region (H : Emb n m nb mb t0 r0 f g fb gb E w) (k : κ2) (hp : PG n f p) (hq : PG m g q) (h : T p q (w k).vec ≤ 0) :
    PG nb fb p ∧ PG mb gb q ∧ 0 < sv nb fb (nb - 1) p ∧ 0 < sv mb gb (mb - 1) q ∧ ∀ c, 0 < T p q (E c).vec := by
  have t2 := H.t2; have r2 := H.r2
  obtain ⟨h1, h2⟩ := (H.bd k).region H.G.hf H.G.hn H.G.hg H.G.hm t2.le r2.le H.ef H.eg hp hq h
  exact ⟨h1, h2, H.strictA k h1 h2 h, H.strictB k h1 h2 h, fun c => H.pos (H.bd k).hf (H.bd k).hn (H.bd k).hg (H.bd k).hm c h1 h2⟩

/-- the window caps are > 0 at each cell outside of the box -/
theorem Emb.out (H : Emb n m nb mb t0 r0 f g fb gb E w) (k : κ2) {t r : ℕ} (ht : t < n) (hr : r < m) (b : ¬ (t0 ≤ t ∧ t < t0 + nb ∧ r0 ≤ r ∧ r < r0 + mb)) : 0 < (w k).F (f t) (g r) := by
  have B := H.bd k
  have hn := B.hn; have hm := B.hm
  have t2 := H.t2; have r2 := H.r2
  have f0 : fb 0 = f t0 := by rw [← H.ef 0 (by omega), add_zero]
  have f1 : fb (nb - 1) = f (t0 + (nb - 1)) := (H.ef (nb - 1) (by omega)).symm
  have g0 : gb 0 = g r0 := by rw [← H.eg 0 (by omega), add_zero]
  have g1 : gb (mb - 1) = g (r0 + (mb - 1)) := (H.eg (mb - 1) (by omega)).symm
  have cx : (t0 ≤ t ∧ t < t0 + nb) ∨ (f t < fb 0 ∨ fb (nb - 1) < f t) := by
    by_cases k : t < t0
    · right; left; rw [f0]; exact H.G.hf _ _ k (by omega)
    · by_cases k' : t < t0 + nb
      · exact Or.inl ⟨by omega, k'⟩
      · right; right; rw [f1]; exact H.G.hf _ _ (by omega) ht
  have cz : (r0 ≤ r ∧ r < r0 + mb) ∨ (g r < gb 0 ∨ gb (mb - 1) < g r) := by
    by_cases k : r < r0
    · right; left; rw [g0]; exact H.G.hg _ _ k (by omega)
    · by_cases k' : r < r0 + mb
      · exact Or.inl ⟨by omega, k'⟩
      · right; right; rw [g1]; exact H.G.hg _ _ (by omega) hr
  refine B.pos ?_ ?_ ?_
  · refine cx.imp (fun k => ⟨t - t0, by omega, ?_⟩) id
    rw [← H.ef (t - t0) (by omega)]; congr 1; omega
  · refine cz.imp (fun k => ⟨r - r0, by omega, ?_⟩) id
    rw [← H.eg (r - r0) (by omega)]; congr 1; omega
  · rcases cx with k | k
    · rcases cz with k' | k'
      · exact absurd ⟨k.1, k.2, k'.1, k'.2⟩ b
      · exact Or.inr k'
    · exact Or.inl k

/-- the forms of the whole system from those of E and w -/
theorem gv_E (v : ZMod n ⊕ ZMod m ⊕ κ1) : gvec n m f g (Sum.elim E w) (v.elim .inl (Sum.elim (.inr ∘ .inl) (.inr ∘ .inr ∘ .inl))) = gvec n m f g E v := by
  rcases v with t | r | c <;> rfl

/-- the values at a point of the box in terms of the window: the same zeros and signs for the box sides -/
theorem Emb.sides (H : Emb n m nb mb t0 r0 f g fb gb E w) (hf : Inc1 nb fb) (hn : 3 ≤ nb) (hg : Inc1 mb gb) (hm : 3 ≤ mb) (hp : PG nb fb p) (hq : PG mb gb q) (ha : 0 < sv nb fb (nb - 1) p) (hb : 0 < sv mb gb (mb - 1) q) :
    (∀ i < n, if t0 ≤ i ∧ i + 1 < t0 + nb then sv n f i p = sv nb fb (i - t0) p else 0 < sv n f i p) ∧
    (∀ i < m, if r0 ≤ i ∧ i + 1 < r0 + mb then sv m g i q = sv mb gb (i - r0) q else 0 < sv m g i q) := by
  have t2 := H.t2; have r2 := H.r2
  constructor
  · intro i hi
    split_ifs with k
    · rw [sv_reg (by omega), sv_reg (by omega), ← H.ef (i - t0) (by omega), ← H.ef (i - t0 + 1) (by omega), show t0 + (i - t0) = i by omega, show t0 + (i - t0 + 1) = i + 1 by omega]
    · exact out_side H.G.hf hf hn H.t1 t2 H.ef hp ha hi k
  · intro i hi
    split_ifs with k
    · rw [sv_reg (by omega), sv_reg (by omega), ← H.eg (i - r0) (by omega), ← H.eg (i - r0 + 1) (by omega), show r0 + (i - r0) = i by omega, show r0 + (i - r0 + 1) = i + 1 by omega]
    · exact out_side H.G.hg hg hm H.r1 r2 H.eg hq hb hi k

end

section

variable {κ1 κ2 : Type} {n m nb mb t0 r0 : ℕ} {f f' g fb fb' gb : ℕ → ℝ} {E E' : κ1 → Ell} {w w' : κ2 → Ell}

/-- a form that is 0 on the sides of the grid is 0 -/
theorem span0 [NeZero n] [NeZero m] {κ : Type} {E : κ → Ell} (G : Grid n m f g E) (D : Dual ℝ (Fin 5 → ℝ)) (hD : ∀ v, D (gvec n m f g E v) = 0) : D = 0 := by
  by_contra k
  obtain ⟨c, p, q, c0, e⟩ := norm_form G k fun v => (hD v).ge
  obtain ⟨c', p', q', c0', e'⟩ := norm_form G (φ := -D) (neg_ne_zero.2 k) fun v => by rw [LinearMap.neg_apply, hD v, neg_zero]
  have x := LinearMap.congr_fun e (Pi.single 0 1)
  have x' := LinearMap.congr_fun e' (Pi.single 0 1)
  rw [LinearMap.smul_apply, TL_apply] at x x'
  rw [LinearMap.neg_apply] at x'
  simp [T] at x x'
  linarith

/-- two lists of increasing columns alone are a grid -/
theorem bare {n m : ℕ} {f g : ℕ → ℝ} (hn : 3 ≤ n) (hm : 3 ≤ m) (hf : Inc1 n f) (hg : Inc1 m g) : Grid n m f g (fun c : Empty => c.elim) where
  hn := hn
  hm := hm
  hf := hf
  hg := hg
  pos := fun c => c.elim
  nb0 := fun c => c.elim
  nb := fun c => c.elim
  bdA := fun c => c.elim
  bdB := fun c => c.elim

theorem win_lattice [NeZero n] [NeZero m] [NeZero nb] [NeZero mb] [Finite κ1] [Finite κ2] (H : Emb n m nb mb t0 r0 f g fb gb E w) (H' : Emb n m nb mb t0 r0 f' g fb' gb E' w') (S : Same n m f g f' g E E')
    (hf : Inc1 nb fb) (hf' : Inc1 nb fb') (hn : 3 ≤ nb) (hg : Inc1 mb gb) (hm : 3 ≤ mb)
    (sg : ∀ t r, t < nb → r < mb → (∀ k, 0 < (w k).F (fb t) (gb r)) → ∀ k, 0 < (w' k).F (fb' t) (gb r))
    (Hw : ∀ φ : Dual ℝ (Fin 5 → ℝ), (∀ v, 0 ≤ φ (gvec nb mb fb gb w v)) → ∃ φ' : Dual ℝ (Fin 5 → ℝ), (∀ v, 0 ≤ φ' (gvec nb mb fb' gb w' v)) ∧ ∀ v, φ' (gvec nb mb fb' gb w' v) = 0 ↔ φ (gvec nb mb fb gb w v) = 0)
    (φ : Dual ℝ (Fin 5 → ℝ)) (h : ∀ v, 0 ≤ φ (gvec n m f g (Sum.elim E w) v)) :
    ∃ φ' : Dual ℝ (Fin 5 → ℝ), (∀ v, 0 ≤ φ' (gvec n m f' g (Sum.elim E' w') v)) ∧ ∀ v, φ' (gvec n m f' g (Sum.elim E' w') v) = 0 ↔ φ (gvec n m f g (Sum.elim E w) v) = 0 := by
  have hs : ∀ D : Dual ℝ (Fin 5 → ℝ), (∀ v, D (gvec n m f g (Sum.elim E w) v) = 0) → D = 0 := fun D hD => span0 H.G D fun v => by rw [← gv_E (w := w)]; exact hD _
  refine cone_ind (gvec n m f g (Sum.elim E w)) hs (fun Z => ∃ φ' : Dual ℝ (Fin 5 → ℝ), (∀ v, 0 ≤ φ' (gvec n m f' g (Sum.elim E' w') v)) ∧ ∀ v, φ' (gvec n m f' g (Sum.elim E' w') v) = 0 ↔ v ∈ Z) ?_ ?_ ?_ φ h
  · exact ⟨0, fun v => le_rfl, fun v => by simp⟩
  · rintro Z Z' ⟨a, a1, a2⟩ ⟨b, b1, b2⟩
    refine ⟨a + b, fun v => add_nonneg (a1 v) (b1 v), fun v => ?_⟩
    rw [LinearMap.add_apply, add_eq_zero_iff_of_nonneg (a1 v) (b1 v), a2, b2]; rfl
  intro φ h0 h hr
  obtain ⟨k, p, q, k0, e⟩ := norm_form H.G h0 fun v => by rw [← gv_E (w := w)]; exact h _
  have val : ∀ x, φ x = k * T p q x := fun x => by rw [e]; rfl
  have nn : ∀ v, 0 ≤ T p q (gvec n m f g (Sum.elim E w) v) := fun v => nonneg_of_mul_nonneg_right (by rw [← val]; exact h v) k0
  have z : ∀ x, φ x = 0 ↔ T p q x = 0 := fun x => by rw [val, mul_eq_zero]; exact ⟨fun x => x.resolve_left k0.ne', Or.inr⟩
  have hp : PG n f p := fun t ht => by have := nn (.inl (t : ZMod n)); rwa [T_A, ZMod.val_natCast_of_lt ht] at this
  have hq : PG m g q := fun t ht => by have := nn (.inr (.inl (t : ZMod m))); rwa [T_B, ZMod.val_natCast_of_lt ht] at this
  suffices Q : ∃ φ' : Dual ℝ (Fin 5 → ℝ), (∀ v, 0 ≤ φ' (gvec n m f' g (Sum.elim E' w') v)) ∧ ∀ v, φ' (gvec n m f' g (Sum.elim E' w') v) = 0 ↔ T p q (gvec n m f g (Sum.elim E w) v) = 0 by
    obtain ⟨φ', a, b⟩ := Q
    exact ⟨φ', a, fun v => by rw [b]; exact (z _).symm⟩
  by_cases c1 : ∃ k0, T p q (w k0).vec = 0
  · -- (1) a window cap is 0
    obtain ⟨k1, hk1⟩ := c1
    obtain ⟨p1, q1, a1, b1, e1⟩ := H.region k1 hp hq hk1.le
    obtain ⟨ψ, y1, y2⟩ := Hw (TL p q) (by
      rintro (t | r | c)
      · rw [TL_apply, T_A]; exact p1 _ (ZMod.val_lt t)
      · rw [TL_apply, T_B]; exact q1 _ (ZMod.val_lt r)
      · exact nn (.inr (.inr (.inr c))))
    have cl : ((nb - 1 : ℕ) : ZMod nb).val = nb - 1 := ZMod.val_natCast_of_lt (by omega)
    have ψ0 : ψ ≠ 0 := by
      rintro rfl
      have := (y2 (.inl ((nb - 1 : ℕ) : ZMod nb))).1 rfl
      rw [TL_apply, T_A, cl] at this
      exact a1.ne' this
    obtain ⟨c, p', q', c0, eψ⟩ := norm_form (bare hn hm hf' hg) ψ0 (by rintro (t | r | c); exacts [y1 (.inl t), y1 (.inr (.inl r)), c.elim])
    have vψ : ∀ x, ψ x = c * T p' q' x := fun x => by rw [eψ]; rfl
    have y1' : ∀ v, 0 ≤ T p' q' (gvec nb mb fb' gb w' v) := fun v => nonneg_of_mul_nonneg_right (by rw [← vψ]; exact y1 v) c0
    have y2' : ∀ v, T p' q' (gvec nb mb fb' gb w' v) = 0 ↔ T p q (gvec nb mb fb gb w v) = 0 := fun v => by
      have := y2 v
      rw [vψ, mul_eq_zero, or_iff_right c0.ne'] at this
      exact this
    have p2 : PG nb fb' p' := fun t ht => by have := y1' (.inl (t : ZMod nb)); rwa [T_A, ZMod.val_natCast_of_lt ht] at this
    have q2 : PG mb gb q' := fun t ht => by have := y1' (.inr (.inl (t : ZMod mb))); rwa [T_B, ZMod.val_natCast_of_lt ht] at this
    have zz : T p' q' (w' k1).vec = 0 := (y2' (.inr (.inr k1))).2 hk1
    have a2 := H'.strictA k1 p2 q2 zz.le
    have b2 := H'.strictB k1 p2 q2 zz.le
    obtain ⟨S1, S2⟩ := H.sides hf hn hg hm p1 q1 a1 b1
    obtain ⟨S1', S2'⟩ := H'.sides hf' hn hg hm p2 q2 a2 b2
    have zA : ∀ t < nb, 0 ≤ sv nb fb' t p' ∧ (sv nb fb' t p' = 0 ↔ sv nb fb t p = 0) := fun t ht => by
      have := y2' (.inl (t : ZMod nb))
      rw [T_A, T_A, ZMod.val_natCast_of_lt ht] at this
      exact ⟨p2 t ht, this⟩
    have zB : ∀ t < mb, 0 ≤ sv mb gb t q' ∧ (sv mb gb t q' = 0 ↔ sv mb gb t q = 0) := fun t ht => by
      have := y2' (.inr (.inl (t : ZMod mb)))
      rw [T_B, T_B, ZMod.val_natCast_of_lt ht] at this
      exact ⟨q2 t ht, this⟩
    have key : ∀ v, 0 ≤ T p' q' (gvec n m f' g (Sum.elim E' w') v) ∧ (T p' q' (gvec n m f' g (Sum.elim E' w') v) = 0 ↔ T p q (gvec n m f g (Sum.elim E w) v) = 0) := by
      rintro (t | r | c | c)
      · rw [T_A, T_A]
        have x := S1 _ (ZMod.val_lt t); have x' := S1' _ (ZMod.val_lt t)
        split_ifs at x x' with l
        · rw [x, x']; exact zA _ (by omega)
        · exact ⟨x'.le, fun q => absurd q x'.ne', fun q => absurd q x.ne'⟩
      · rw [T_B, T_B]
        have x := S2 _ (ZMod.val_lt r); have x' := S2' _ (ZMod.val_lt r)
        split_ifs at x x' with l
        · rw [x, x']; exact zB _ (by omega)
        · exact ⟨x'.le, fun q => absurd q x'.ne', fun q => absurd q x.ne'⟩
      · have x : 0 < T p q (E c).vec := e1 c
        have x' : 0 < T p' q' (E' c).vec := H'.pos hf' hn hg hm c p2 q2
        exact ⟨x'.le, fun q => absurd q x'.ne', fun q => absurd q x.ne'⟩
      · exact ⟨y1' (.inr (.inr c)), y2' (.inr (.inr c))⟩
    exact ⟨TL p' q', fun v => (key v).1, fun v => (key v).2⟩
  -- all window caps are > 0
  have wp : ∀ k, 0 < T p q (w k).vec := fun k => lt_of_le_of_ne (nn (.inr (.inr (.inr k)))) fun q => c1 ⟨k, q.symm⟩
  by_cases c2 : ∃ c, T p q (E c).vec = 0
  · -- (2) a cap of the grid is 0
    obtain ⟨c, hc⟩ := c2
    obtain ⟨φ', x1, x2⟩ := PT4.Cls.lattice H.G H'.G S (TL p q) fun v => by rw [← gv_E (w := w)]; exact nn _
    have φ0 : φ' ≠ 0 := by
      rintro rfl
      have := span0 H.G (TL p q) fun v => (x2 v).1 rfl
      have := LinearMap.congr_fun this (Pi.single 0 1)
      simp [TL_apply, T] at this
    obtain ⟨c', p', q', c0, e'⟩ := norm_form H'.G φ0 x1
    have v' : ∀ x, φ' x = c' * T p' q' x := fun x => by rw [e']; rfl
    have y1 : ∀ v, 0 ≤ T p' q' (gvec n m f' g E' v) := fun v => nonneg_of_mul_nonneg_right (by rw [← v']; exact x1 v) c0
    have y2 : ∀ v, T p' q' (gvec n m f' g E' v) = 0 ↔ T p q (gvec n m f g E v) = 0 := fun v => by
      have := x2 v
      rw [v', mul_eq_zero, or_iff_right c0.ne'] at this
      exact this
    have p2 : PG n f' p' := fun t ht => by have := y1 (.inl (t : ZMod n)); rwa [T_A, ZMod.val_natCast_of_lt ht] at this
    have q2 : PG m g q' := fun t ht => by have := y1 (.inr (.inl (t : ZMod m))); rwa [T_B, ZMod.val_natCast_of_lt ht] at this
    have zz : T p' q' (E' c).vec = 0 := (y2 (.inr (.inr c))).2 hc
    have wp' : ∀ k, 0 < T p' q' (w' k).vec := fun k => not_le.1 fun l => absurd zz (((H'.region k p2 q2 l).2.2.2.2 c).ne')
    have key : ∀ v, 0 ≤ T p' q' (gvec n m f' g (Sum.elim E' w') v) ∧ (T p' q' (gvec n m f' g (Sum.elim E' w') v) = 0 ↔ T p q (gvec n m f g (Sum.elim E w) v) = 0) := by
      rintro (t | r | c | c)
      · exact ⟨y1 (.inl t), y2 (.inl t)⟩
      · exact ⟨y1 (.inr (.inl r)), y2 (.inr (.inl r))⟩
      · exact ⟨y1 (.inr (.inr c)), y2 (.inr (.inr c))⟩
      · exact ⟨(wp' c).le, fun q => absurd q (wp' c).ne', fun q => absurd q (wp c).ne'⟩
    exact ⟨TL p' q', fun v => (key v).1, fun v => (key v).2⟩
  -- (3) all caps are > 0
  have ep : ∀ c, 0 < T p q (E c).vec := fun c => lt_of_le_of_ne (nn (.inr (.inr (.inl c)))) fun q => c2 ⟨c, q.symm⟩
  have rk : Rk n m f g E p q := by
    intro D hD
    obtain ⟨c, hc⟩ := hr D fun v x => by
      have x := (z _).1 x
      rcases v with t | r | c | c
      · exact hD (.inl t) x
      · exact hD (.inr (.inl r)) x
      · exact absurd x (ep c).ne'
      · exact absurd x (wp c).ne'
    exact ⟨c * k, by rw [hc, e, smul_smul]⟩
  rcases extreme H.G hp hq rk with ⟨t, r, ht, hr', ep', eq'⟩ | ⟨t, r, t', r', θ, c, -, -, -, -, -, -, -, -, -, -, -, ex, e0, -⟩
  · have wp' : ∀ k, 0 < (w' k).F (f' t) (g r) := by
      have wq : ∀ k, 0 < (w k).F (f t) (g r) := fun k => by have := wp k; rwa [ep', eq', T_vec] at this
      intro k
      by_cases b : t0 ≤ t ∧ t < t0 + nb ∧ r0 ≤ r ∧ r < r0 + mb
      · have et := H'.ef (t - t0) (by omega); have er := H'.eg (r - r0) (by omega)
        have et' := H.ef (t - t0) (by omega); have er' := H.eg (r - r0) (by omega)
        rw [show t0 + (t - t0) = t by omega] at et et'
        rw [show r0 + (r - r0) = r by omega] at er er'
        have := sg (t - t0) (r - r0) (by omega) (by omega) (fun k => by rw [← et', ← er]; exact wq k) k
        rwa [← et, ← er] at this
      · exact H'.out k ht hr' b
    have key : ∀ v, 0 ≤ T (pt (f' t)) (pt (g r)) (gvec n m f' g (Sum.elim E' w') v) ∧ (T (pt (f' t)) (pt (g r)) (gvec n m f' g (Sum.elim E' w') v) = 0 ↔ T p q (gvec n m f g (Sum.elim E w) v) = 0) := by
      rw [ep', eq']
      rintro (i | j | c | c)
      · have := side_same H.G H'.G ht hr' (.inl i); exact ⟨this.2.1, this.2.2.symm⟩
      · have := side_same H.G H'.G ht hr' (.inr j); exact ⟨this.2.1, this.2.2.symm⟩
      · have x := ep c
        rw [ep', eq', T_vec] at x
        have x' := (S.pos ht hr').1 x
        rw [T_C, T_C]
        simp only [Sum.elim_inl, T_vec]
        exact ⟨x'.le, fun q => absurd q x'.ne', fun q => absurd q x.ne'⟩
      · have x := wp c
        rw [ep', eq', T_vec] at x
        have x' := wp' c
        rw [T_C, T_C]
        simp only [Sum.elim_inr, T_vec]
        exact ⟨x'.le, fun q => absurd q x'.ne', fun q => absurd q x.ne'⟩
    exact ⟨TL (pt (f' t)) (pt (g r)), fun v => (key v).1, fun v => (key v).2⟩
  · have := ep c
    rw [ex, T_vec, T_vec, e0] at this
    exact absurd this (lt_irrefl _)

end

end PT4.Fb
