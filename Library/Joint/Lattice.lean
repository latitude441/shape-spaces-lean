/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Classes.Lattice

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE LOCAL LATTICE LEMMA. Two grids with the same numbers of columns and rows, the same rows and the same signs of all caps at all cells have the same zero sets of non-negative forms, if (left part) at the columns with numbers < n0 no hole cell of one cap is a neighbour of a hole cell of another cap, in both grids, and (right part) from the column n0-2 on the columns are the same numbers in both grids, and each cap is the same ellipse in both grids or is > 0 at all these columns in both grids. In the right part holes of different caps may overlap.
By `cone_ind` it is enough to treat a form k T(p,q) whose zeros span a hyperplane. Let H be the column number n0-1.
(1) p.1 < H. Then p and all points near p lie in grid intervals [f t, f(t+1)] with t+1 < n0, so the proof uses the condition on neighbours only at the columns with numbers < n0: p, q are a cell, or the zero of a cap on a grid edge with a hole cell at one end, and the other grid has a point with the same zero set.
(2) p.1 >= H. Then the SAME point (p,q) serves for the second grid. p lies in an interval [f t, f(t+1)] with t >= n0-2, above the chord. The sides s >= n0-2 of A and the closing side are the same in both grids; the sides s < n0-2 are > 0 at p in both grids, because p.1 > f(s+1) and p is above the parabola. A cap that is not the same ellipse in both grids is > 0 at the four corners of the grid rectangle, so it is > 0 at (p,q) in both grids (`cap_mean`). All other vectors are the same.

Notes on the statements. Nothing is assumed on rims or on rigidity. No cited theorem, no table.

=== STATEMENTS
* GridL, far_point, lattice_loc : Words. Two grids have n columns and m rows, given by increasing numbers f(t) and f'(t), and the same rows g(r); caps E_c and E'_c with the same names c. `GridL` with a number n0: at the columns with numbers < n0 no hole cell of one cap is equal to or a neighbour of a hole cell of another cap, and no hole meets the first or last row or column.
* left : The grid interval of a point on the left of the column n0-1
* shrink : a point stays on the left of a number under a small change
* dirs : Two directions that stay in A x B: one of them keeps all caps that are zero
* extreme : THE EXTREME FORMS: open cells and zeros of a cap on a grid edge
* side_same : a cell has the same sides in both grids
* edge : The zero of a cap on a grid edge has a partner in the other grid
* mean_pos : a cap that is > 0 at the four corners of a grid rectangle is > 0 in it
-/

/-! # Joint: lattice

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.Red PT4.Arith

namespace PT4.Cls.J

/-- A GRID WITH CAPS, LOCAL FORM: as `Grid`, but the two conditions on pairs of caps are asked only at the columns with numbers < n0 -/
structure GridL {κ : Type} (n m n0 : ℕ) (f g : ℕ → ℝ) (E : κ → Ell) : Prop where
  hn : 3 ≤ n
  hm : 3 ≤ m
  h2 : 2 ≤ n0
  h3 : n0 ≤ n
  hf : Inc1 n f
  hg : Inc1 m g
  pos : ∀ c, 0 < (E c).la ∧ 0 < (E c).mu
  nb0 : ∀ c c', c ≠ c' → ∀ t r, t < n0 → r < m → (E c).F (f t) (g r) < 0 → 0 < (E c').F (f t) (g r)
  nb : ∀ c c', c ≠ c' → ∀ t t' r r', t < n0 → t' < n0 → r < m → r' < m → t ≤ t' + 1 → t' ≤ t + 1 → r ≤ r' + 1 → r' ≤ r + 1 → (t = t' ∨ r = r') →
    (E c).F (f t) (g r) < 0 → 0 ≤ (E c').F (f t') (g r')
  bdA : ∀ c r, r < m → 0 ≤ (E c).F (f 0) (g r) ∧ 0 ≤ (E c).F (f (n - 1)) (g r)
  bdB : ∀ c t, t < n → 0 ≤ (E c).F (f t) (g 0) ∧ 0 ≤ (E c).F (f t) (g (m - 1))

section

variable {κ : Type} {n m n0 : ℕ} {f g : ℕ → ℝ} {E : κ → Ell} {p q : ℝ × ℝ}

/-- the grid without its caps -/
theorem GridL.bare (G : GridL n m n0 f g E) : Grid n m f g (fun c : Empty => c.elim) where
  hn := G.hn
  hm := G.hm
  hf := G.hf
  hg := G.hg
  pos := fun c => c.elim
  nb0 := fun c => c.elim
  nb := fun c => c.elim
  bdA := fun c => c.elim
  bdB := fun c => c.elim

theorem norm_form [NeZero n] [NeZero m] (G : GridL n m n0 f g E) {φ : Dual ℝ (Fin 5 → ℝ)} (h0 : φ ≠ 0) (h : ∀ v, 0 ≤ φ (gvec n m f g E v)) :
    ∃ (c : ℝ) (p q : ℝ × ℝ), 0 < c ∧ φ = c • TL p q := by
  refine PT4.Cls.norm_form G.bare h0 ?_
  rintro (i | j | c)
  · exact h (.inl i)
  · exact h (.inr (.inl j))
  · exact c.elim

/-- the grid interval of a point on the left of the column n0-1 -/
theorem GridL.left (G : GridL n m n0 f g E) (hl : p.1 < f (n0 - 1)) {t : ℕ} (ht : t + 1 < n) (h : f t ≤ p.1) : t + 1 < n0 := by
  by_contra k
  have h2 := G.h2
  rcases Nat.lt_or_ge (n0 - 1) t with q | q
  · have := G.hf (n0 - 1) t q (by omega); linarith
  · have e : t = n0 - 1 := by omega
    rw [e] at h; linarith

/-- a point stays on the left of a number under a small change -/
theorem shrink {H : ℝ} (hl : p.1 < H) (d : ℝ × ℝ) : ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ ε → (p + δ • d).1 < H := by
  have k : 0 < |d.1| + 1 := by positivity
  refine ⟨(H - p.1) / (2 * (|d.1| + 1)), div_pos (by linarith) (by linarith), fun δ d0 d1 => ?_⟩
  rw [le_div_iff₀ (by linarith)] at d1
  have a := le_abs_self d.1
  have b := mul_le_mul_of_nonneg_left a d0
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  nlinarith

/-! ## 1. The left part -/
theorem not_both (G : GridL n m n0 f g E) (hl : p.1 < f (n0 - 1)) (hp : PG n f p) (hq : PG m g q) {c c' : κ} (hc : c ≠ c') : ¬ (T p q (E c).vec < 0 ∧ T p q (E c').vec < 0) := by
  rintro ⟨h, h'⟩
  obtain ⟨t, a, ht, a0, a1, a2, a3⟩ := pg_chord G.hf G.hn hp
  obtain ⟨r, b, hr, b0, b1, b2, b3⟩ := pg_chord G.hg G.hm hq
  have ht0 : t + 1 < n0 := G.left hl ht (by
    have := mul_nonneg a0 (sub_nonneg.2 (G.hf t (t + 1) (by omega) ht).le)
    linarith)
  have M := (cap_mean (E c) (G.pos c).1.le (G.pos c).2.le a2 a3 b2 b3).trans_lt h
  have M' := (cap_mean (E c') (G.pos c').1.le (G.pos c').2.le a2 a3 b2 b3).trans_lt h'
  have s := F_sep (E c) (f t) (f (t + 1)) (g r) (g (r + 1))
  have s' := F_sep (E c') (f t) (f (t + 1)) (g r) (g (r + 1))
  -- the neighbours of a hole cell, for both caps
  have N : ∀ {d d' : κ}, d ≠ d' → ∀ t1 r1 t2 r2, (t1 = t ∨ t1 = t + 1) → (r1 = r ∨ r1 = r + 1) → (t2 = t ∨ t2 = t + 1) → (r2 = r ∨ r2 = r + 1) → (t1 = t2 ∨ r1 = r2) →
      (E d).F (f t1) (g r1) < 0 → 0 ≤ (E d').F (f t2) (g r2) := fun hd t1 r1 t2 r2 e1 e2 e3 e4 e5 hF =>
    G.nb _ _ hd t1 t2 r1 r2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e5 hF
  have L : ∀ x : ℕ, x = x ∨ x = x + 1 := fun x => Or.inl rfl
  have R : ∀ x : ℕ, x + 1 = x ∨ x + 1 = x + 1 := fun x => Or.inr rfl
  rcases neg_corner a0 a1 b0 b1 M with w | w | w | w
  · have n1 := N hc t r (t + 1) r (L t) (L r) (R t) (L r) (Or.inr rfl) w
    have n2 := N hc t r t (r + 1) (L t) (L r) (L t) (R r) (Or.inl rfl) w
    have n0 := N hc t r t r (L t) (L r) (L t) (L r) (Or.inl rfl) w
    rcases neg_corner a0 a1 b0 b1 M' with v | v | v | v
    · linarith
    · linarith
    · linarith
    · have m1 := N hc.symm (t + 1) (r + 1) (t + 1) r (R t) (R r) (R t) (L r) (Or.inl rfl) v
      have m2 := N hc.symm (t + 1) (r + 1) t (r + 1) (R t) (R r) (L t) (R r) (Or.inr rfl) v
      exact diag a0 a1 b0 b1 s s' M M' w m1 m2 v n1 n2
  · have n1 := N hc (t + 1) r t r (R t) (L r) (L t) (L r) (Or.inr rfl) w
    have n2 := N hc (t + 1) r (t + 1) (r + 1) (R t) (L r) (R t) (R r) (Or.inl rfl) w
    have n0 := N hc (t + 1) r (t + 1) r (R t) (L r) (R t) (L r) (Or.inl rfl) w
    rcases neg_corner a0 a1 b0 b1 M' with v | v | v | v
    · linarith
    · linarith
    · have m1 := N hc.symm t (r + 1) t r (L t) (R r) (L t) (L r) (Or.inl rfl) v
      have m2 := N hc.symm t (r + 1) (t + 1) (r + 1) (L t) (R r) (R t) (R r) (Or.inr rfl) v
      exact diag2 a0 a1 b0 b1 s s' M M' w m1 m2 v n1 n2
    · linarith
  · have n1 := N hc t (r + 1) t r (L t) (R r) (L t) (L r) (Or.inl rfl) w
    have n2 := N hc t (r + 1) (t + 1) (r + 1) (L t) (R r) (R t) (R r) (Or.inr rfl) w
    have n0 := N hc t (r + 1) t (r + 1) (L t) (R r) (L t) (R r) (Or.inl rfl) w
    rcases neg_corner a0 a1 b0 b1 M' with v | v | v | v
    · linarith
    · have m1 := N hc.symm (t + 1) r t r (R t) (L r) (L t) (L r) (Or.inr rfl) v
      have m2 := N hc.symm (t + 1) r (t + 1) (r + 1) (R t) (L r) (R t) (R r) (Or.inl rfl) v
      exact diag2 a0 a1 b0 b1 s' s M' M v n1 n2 w m1 m2
    · linarith
    · linarith
  · have n1 := N hc (t + 1) (r + 1) (t + 1) r (R t) (R r) (R t) (L r) (Or.inl rfl) w
    have n2 := N hc (t + 1) (r + 1) t (r + 1) (R t) (R r) (L t) (R r) (Or.inr rfl) w
    have n0 := N hc (t + 1) (r + 1) (t + 1) (r + 1) (R t) (R r) (R t) (R r) (Or.inl rfl) w
    rcases neg_corner a0 a1 b0 b1 M' with v | v | v | v
    · have m1 := N hc.symm t r (t + 1) r (L t) (L r) (R t) (L r) (Or.inr rfl) v
      have m2 := N hc.symm t r t (r + 1) (L t) (L r) (L t) (R r) (Or.inl rfl) v
      exact diag a0 a1 b0 b1 s' s M' M v n1 n2 w m1 m2
    · linarith
    · linarith
    · linarith

/-- two directions that stay in A x B: one of them keeps all caps that are zero -/
theorem dirs (G : GridL n m n0 f g E) {a b a' b' : ℝ × ℝ}
    (h : ∀ s t : ℝ, ∃ ε : ℝ, 0 < ε ∧ (p + ε • (s • a + t • a')).1 < f (n0 - 1) ∧ PG n f (p + ε • (s • a + t • a')) ∧ PG m g (q + ε • (s • b + t • b'))) :
    ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧ ∀ c, T p q (E c).vec = 0 → Dl (s • a + t • a') (s • b + t • b') (E c).vec = 0 := by
  obtain ⟨s, t, h1, h2⟩ := two_dir {c | T p q (E c).vec = 0} (fun c => Dl a b (E c).vec) (fun c => Dl a' b' (E c).vec) (by
    intro w hw w' hw' hne s t ⟨k, k'⟩
    obtain ⟨ε, e0, hl, hp, hq⟩ := h s t
    refine not_both G hl hp hq hne ⟨?_, ?_⟩
    · have e : T (p + ε • (s • a + t • a')) (q + ε • (s • b + t • b')) (E w).vec = T p q (E w).vec + ε * (s * Dl a b (E w).vec + t * Dl a' b' (E w).vec) := by
        simp only [T, Dl_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have hw0 : T p q (E w).vec = 0 := hw
      rw [e, hw0, zero_add]; exact mul_neg_of_pos_of_neg e0 k
    · have e : T (p + ε • (s • a + t • a')) (q + ε • (s • b + t • b')) (E w').vec = T p q (E w').vec + ε * (s * Dl a b (E w').vec + t * Dl a' b' (E w').vec) := by
        simp only [T, Dl_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have hw0 : T p q (E w').vec = 0 := hw'
      rw [e, hw0, zero_add]; exact mul_neg_of_pos_of_neg e0 k')
  refine ⟨s, t, h1, fun c hc => ?_⟩
  have := h2 c hc
  simp only [Dl_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this ⊢
  linarith

theorem inner_dir (h : ∀ t < n, 0 < sv n f t p) (d : ℝ × ℝ) : ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ ε → PG n f (p + δ • d) := by
  obtain ⟨ε, e0, he⟩ := small n (fun t => sv n f t p) (fun t => d.1 * side n f t 1 + d.2 * side n f t 2) h
  exact ⟨ε, e0, fun δ d0 d1 t ht => by rw [sv_add]; exact he δ d0 d1 t ht⟩

/-- p is not inside A -/
theorem no_innerA (G : GridL n m n0 f g E) (hl : p.1 < f (n0 - 1)) (hq : PG m g q) (hr : Rk n m f g E p q) (h : ∀ t < n, 0 < sv n f t p) [NeZero n] : False := by
  obtain ⟨s, t, h1, h2⟩ := dirs (p := p) (q := q) (a := (1, 0)) (b := 0) (a' := (0, 1)) (b' := 0) G (fun s t => by
    obtain ⟨ε, e0, he⟩ := inner_dir h (s • ((1, 0) : ℝ × ℝ) + t • ((0, 1) : ℝ × ℝ))
    obtain ⟨ε', e0', he'⟩ := shrink hl (s • ((1, 0) : ℝ × ℝ) + t • ((0, 1) : ℝ × ℝ))
    exact ⟨min ε ε', lt_min e0 e0', he' _ (lt_min e0 e0').le (min_le_right _ _), he _ (lt_min e0 e0').le (min_le_left _ _), by simpa using hq⟩)
  have := (hr.dir (a := s • ((1, 0) : ℝ × ℝ) + t • ((0, 1) : ℝ × ℝ)) (b := s • (0 : ℝ × ℝ) + t • (0 : ℝ × ℝ)) (by
    rintro (i | j | c) hv
    · rw [T_A] at hv; exact absurd hv (h _ (ZMod.val_lt i)).ne'
    · rw [Dl_B]; simp
    · exact h2 c hv)).1
  have e1 := congrArg Prod.fst this
  have e2 := congrArg Prod.snd this
  simp at e1 e2
  rcases h1 with k | k
  · exact k e1
  · exact k e2

theorem no_innerB (G : GridL n m n0 f g E) (hl : p.1 < f (n0 - 1)) (hp : PG n f p) (hr : Rk n m f g E p q) (h : ∀ t < m, 0 < sv m g t q) [NeZero m] : False := by
  obtain ⟨s, t, h1, h2⟩ := dirs (p := p) (q := q) (a := 0) (b := (1, 0)) (a' := 0) (b' := (0, 1)) G (fun s t => by
    obtain ⟨ε, e0, he⟩ := inner_dir h (s • ((1, 0) : ℝ × ℝ) + t • ((0, 1) : ℝ × ℝ))
    exact ⟨ε, e0, by simpa using hl, by simpa using hp, he ε e0.le le_rfl⟩)
  have := (hr.dir (a := s • (0 : ℝ × ℝ) + t • (0 : ℝ × ℝ)) (b := s • ((1, 0) : ℝ × ℝ) + t • ((0, 1) : ℝ × ℝ)) (by
    rintro (i | j | c) hv
    · rw [Dl_A]; simp
    · rw [T_B] at hv; exact absurd hv (h _ (ZMod.val_lt j)).ne'
    · exact h2 c hv)).2
  have e1 := congrArg Prod.fst this
  have e2 := congrArg Prod.snd this
  simp at e1 e2
  rcases h1 with k | k
  · exact k e1
  · exact k e2

theorem no_segs (G : GridL n m n0 f g E) (hl : p.1 < f (n0 - 1)) (hr : Rk n m f g E p q) {P Q P' Q' : ℝ × ℝ} {θ η : ℝ} (S : Seg n f p P Q θ) (S' : Seg m g q P' Q' η) [NeZero n] [NeZero m] : False := by
  obtain ⟨s, t, h1, h2⟩ := dirs (p := p) (q := q) (a := Q - P) (b := 0) (a' := 0) (b' := Q' - P') G (fun s t => by
    obtain ⟨ε, e0, he⟩ := S.move s
    obtain ⟨ε', e0', he'⟩ := S'.move t
    obtain ⟨ε'', e0'', he''⟩ := shrink hl (s • (Q - P))
    have m0 : 0 < min ε'' (min ε ε') := lt_min e0'' (lt_min e0 e0')
    refine ⟨min ε'' (min ε ε'), m0, ?_, ?_, ?_⟩
    · have := he'' _ m0.le (min_le_left _ _)
      simpa using this
    · have := he _ m0.le ((min_le_right _ _).trans (min_le_left _ _))
      simpa using this
    · have := he' _ m0.le ((min_le_right _ _).trans (min_le_right _ _))
      simpa using this)
  obtain ⟨e1, e2⟩ := hr.dir (a := s • (Q - P) + t • (0 : ℝ × ℝ)) (b := s • (0 : ℝ × ℝ) + t • (Q' - P')) (by
    rintro (i | j | c) hv
    · rw [T_A] at hv
      rw [Dl_A]
      have := S.side (ZMod.val_lt i) hv
      simp only [smul_zero, add_zero, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination s * this
    · rw [T_B] at hv
      rw [Dl_B]
      have := S'.side (ZMod.val_lt j) hv
      simp only [smul_zero, zero_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination t * this
    · exact h2 c hv)
  rw [smul_zero, add_zero, smul_eq_zero] at e1
  rw [smul_zero, zero_add, smul_eq_zero] at e2
  rcases h1 with k | k
  · exact S.ne (sub_eq_zero.1 (e1.resolve_left k)).symm
  · exact S'.ne (sub_eq_zero.1 (e2.resolve_left k)).symm

/-- THE EXTREME FORMS: open cells and zeros of a cap on a grid edge -/
theorem extreme [NeZero n] [NeZero m] (G : GridL n m n0 f g E) (hl : p.1 < f (n0 - 1)) (hp : PG n f p) (hq : PG m g q) (hr : Rk n m f g E p q) :
    (∃ t r, t < n0 ∧ r < m ∧ p = pt (f t) ∧ q = pt (g r)) ∨
    ∃ t r t' r' θ c, t < n0 ∧ r < m ∧ t' < n0 ∧ r' < m ∧ t ≤ t' + 1 ∧ t' ≤ t + 1 ∧ r ≤ r' + 1 ∧ r' ≤ r + 1 ∧ (t = t' ∨ r = r') ∧ 0 < θ ∧ θ < 1 ∧
      (∀ x, T p q x = (1 - θ) * T (pt (f t)) (pt (g r)) x + θ * T (pt (f t')) (pt (g r')) x) ∧
      (1 - θ) * (E c).F (f t) (g r) + θ * (E c).F (f t') (g r') = 0 ∧ (E c).F (f t) (g r) ≠ (E c).F (f t') (g r') := by
  have l1 : n - 1 < n := by have := G.hn; omega
  have l2 : m - 1 < m := by have := G.hm; omega
  have n00 : 0 < n := by omega
  have m0 : 0 < m := by omega
  -- a closing side of A gives a cap with two values >= 0 and mean 0
  have two : ∀ {a b θ : ℝ}, 0 < θ → θ < 1 → 0 ≤ a → 0 ≤ b → (1 - θ) * a + θ * b = 0 → a = b := by
    intro a b θ t0 t1 ha hb h
    have h1 := mul_nonneg (by linarith : 0 ≤ 1 - θ) ha
    have h2 := mul_nonneg t0.le hb
    have a0 : a = 0 := (mul_eq_zero.1 (le_antisymm (by linarith) h1)).resolve_left (by linarith)
    have b0 : b = 0 := (mul_eq_zero.1 (le_antisymm (by linarith) h2)).resolve_left t0.ne'
    rw [a0, b0]
  have segs : ∀ {t θ}, t + 1 < n → 0 < θ → θ < 1 → p = mx θ (pt (f t)) (pt (f (t + 1))) → Seg n f p (pt (f t)) (pt (f (t + 1))) θ := fun ht t0 t1 e =>
    ⟨pg_pt G.hf G.hn (by omega), pg_pt G.hf G.hn ht, pt_ne (G.hf _ _ (by omega) ht).ne, t0, t1, e⟩
  have segc : ∀ {θ}, 0 < θ → θ < 1 → p = mx θ (pt (f 0)) (pt (f (n - 1))) → Seg n f p (pt (f 0)) (pt (f (n - 1))) θ := fun t0 t1 e =>
    ⟨pg_pt G.hf G.hn n00, pg_pt G.hf G.hn l1, pt_ne (G.hf _ _ (by have := G.hn; omega) l1).ne, t0, t1, e⟩
  have segs' : ∀ {t θ}, t + 1 < m → 0 < θ → θ < 1 → q = mx θ (pt (g t)) (pt (g (t + 1))) → Seg m g q (pt (g t)) (pt (g (t + 1))) θ := fun ht t0 t1 e =>
    ⟨pg_pt G.hg G.hm (by omega), pg_pt G.hg G.hm ht, pt_ne (G.hg _ _ (by omega) ht).ne, t0, t1, e⟩
  have segc' : ∀ {θ}, 0 < θ → θ < 1 → q = mx θ (pt (g 0)) (pt (g (m - 1))) → Seg m g q (pt (g 0)) (pt (g (m - 1))) θ := fun t0 t1 e =>
    ⟨pg_pt G.hg G.hm m0, pg_pt G.hg G.hm l2, pt_ne (G.hg _ _ (by have := G.hm; omega) l2).ne, t0, t1, e⟩
  -- the numbers of the columns are < n0
  have vx : ∀ {t}, t < n → p = pt (f t) → t < n0 := by
    intro t ht ep
    have e1 : p.1 = f t := by rw [ep]; rfl
    by_contra k
    have h2 := G.h2
    have := G.hf (n0 - 1) t (by omega) ht
    linarith
  have sx : ∀ {t θ}, t + 1 < n → 0 < θ → θ < 1 → p = mx θ (pt (f t)) (pt (f (t + 1))) → t + 1 < n0 := by
    intro t θ ht t0 t1 ep
    refine G.left hl ht ?_
    have e1 : p.1 = (1 - θ) * f t + θ * f (t + 1) := by rw [ep]; rfl
    have := mul_nonneg t0.le (sub_nonneg.2 (G.hf t (t + 1) (by omega) ht).le)
    linarith
  rcases pg_cases G.hf G.hn hp with ⟨t, ht, ep⟩ | ⟨t, θ, ht, t0, t1, ep⟩ | ⟨θ, t0, t1, ep⟩ | h
  · rcases pg_cases G.hg G.hm hq with ⟨r, hr', eq⟩ | ⟨r, η, hr', s0, s1, eq⟩ | ⟨η, s0, s1, eq⟩ | h'
    · exact Or.inl ⟨t, r, vx ht ep, hr', ep, eq⟩
    · obtain ⟨c, c1, c2⟩ := segB hr (segs' hr' s0 s1 eq)
      rw [ep, T_vec, T_vec] at c1 c2
      refine Or.inr ⟨t, r, t, r + 1, η, c, vx ht ep, by omega, vx ht ep, hr', by omega, by omega, by omega, by omega, Or.inl rfl, s0, s1, fun x => ?_, c1, c2⟩
      rw [ep, eq]; simp only [T, mx]; ring
    · obtain ⟨c, c1, c2⟩ := segB hr (segc' s0 s1 eq)
      rw [ep, T_vec, T_vec] at c1 c2
      exact absurd (two s0 s1 (G.bdB c t ht).1 (G.bdB c t ht).2 c1) c2
    · exact (no_innerB G hl hp hr h').elim
  · rcases pg_cases G.hg G.hm hq with ⟨r, hr', eq⟩ | ⟨r, η, hr', s0, s1, eq⟩ | ⟨η, s0, s1, eq⟩ | h'
    · obtain ⟨c, c1, c2⟩ := segA hr (segs ht t0 t1 ep)
      rw [eq, T_vec, T_vec] at c1 c2
      refine Or.inr ⟨t, r, t + 1, r, θ, c, by have := sx ht t0 t1 ep; omega, hr', sx ht t0 t1 ep, hr', by omega, by omega, by omega, by omega, Or.inr rfl, t0, t1, fun x => ?_, c1, c2⟩
      rw [ep, eq]; simp only [T, mx]; ring
    · exact (no_segs G hl hr (segs ht t0 t1 ep) (segs' hr' s0 s1 eq)).elim
    · exact (no_segs G hl hr (segs ht t0 t1 ep) (segc' s0 s1 eq)).elim
    · exact (no_innerB G hl hp hr h').elim
  · rcases pg_cases G.hg G.hm hq with ⟨r, hr', eq⟩ | ⟨r, η, hr', s0, s1, eq⟩ | ⟨η, s0, s1, eq⟩ | h'
    · obtain ⟨c, c1, c2⟩ := segA hr (segc t0 t1 ep)
      rw [eq, T_vec, T_vec] at c1 c2
      exact absurd (two t0 t1 (G.bdA c r hr').1 (G.bdA c r hr').2 c1) c2
    · exact (no_segs G hl hr (segc t0 t1 ep) (segs' hr' s0 s1 eq)).elim
    · exact (no_segs G hl hr (segc t0 t1 ep) (segc' s0 s1 eq)).elim
    · exact (no_innerB G hl hp hr h').elim
  · exact (no_innerA G hl hq hr h).elim

end

section

variable {κ : Type} {n m n0 : ℕ} {f g f' g' : ℕ → ℝ} {E E' : κ → Ell}

/-- a cell has the same sides in both grids -/
theorem side_same [NeZero n] [NeZero m] (G : GridL n m n0 f g E) (G' : GridL n m n0 f' g' E') {t r : ℕ} (ht : t < n) (hr : r < m) (v : ZMod n ⊕ ZMod m) :
    0 ≤ T (pt (f t)) (pt (g r)) (gvec n m f g E (v.elim .inl fun j => .inr (.inl j))) ∧ 0 ≤ T (pt (f' t)) (pt (g' r)) (gvec n m f' g' E' (v.elim .inl fun j => .inr (.inl j))) ∧
    (T (pt (f t)) (pt (g r)) (gvec n m f g E (v.elim .inl fun j => .inr (.inl j))) = 0 ↔ T (pt (f' t)) (pt (g' r)) (gvec n m f' g' E' (v.elim .inl fun j => .inr (.inl j))) = 0) := by
  rcases v with i | j
  · simp only [Sum.elim_inl, T_A]
    have a := sv_pt G.hf G.hn (ZMod.val_lt i) ht
    have b := sv_pt G'.hf G'.hn (ZMod.val_lt i) ht
    exact ⟨a.1, b.1, a.2.trans b.2.symm⟩
  · simp only [Sum.elim_inr, T_B]
    have a := sv_pt G.hg G.hm (ZMod.val_lt j) hr
    have b := sv_pt G'.hg G'.hm (ZMod.val_lt j) hr
    exact ⟨a.1, b.1, a.2.trans b.2.symm⟩

/-- the zero of a cap on a grid edge has a partner in the other grid -/
theorem edge [NeZero n] [NeZero m] (G : GridL n m n0 f g E) (G' : GridL n m n0 f' g' E') (S : Same n m f g f' g' E E') {t r t' r' : ℕ} (hs : t < n0) (hr : r < m) (hs' : t' < n0) (hr' : r' < m)
    (h1 : t ≤ t' + 1) (h2 : t' ≤ t + 1) (h3 : r ≤ r' + 1) (h4 : r' ≤ r + 1) (h5 : t = t' ∨ r = r') {θ : ℝ} (t0 : 0 < θ) (t1 : θ < 1) {c : κ}
    (e : (1 - θ) * (E c).F (f t) (g r) + θ * (E c).F (f t') (g r') = 0) (hc : (E c).F (f t) (g r) < 0) :
    ∃ φ' : Dual ℝ (Fin 5 → ℝ), (∀ v, 0 ≤ φ' (gvec n m f' g' E' v)) ∧
      ∀ v, φ' (gvec n m f' g' E' v) = 0 ↔ (1 - θ) * T (pt (f t)) (pt (g r)) (gvec n m f g E v) + θ * T (pt (f t')) (pt (g r')) (gvec n m f g E v) = 0 := by
  have ht : t < n := lt_of_lt_of_le hs G.h3
  have ht' : t' < n := lt_of_lt_of_le hs' G.h3
  have hc1 : 0 < (E c).F (f t') (g r') := by
    have := mul_pos (sub_pos.2 t1) (neg_pos.2 hc)
    by_contra k
    have := mul_nonneg t0.le (neg_nonneg.2 (not_lt.1 k))
    linarith
  have a0 := (S c t r ht hr).1.1 hc
  have a1 := (S.pos ht' hr').1 hc1
  have d : 0 < (E' c).F (f' t') (g' r') - (E' c).F (f' t) (g' r) := by linarith
  obtain ⟨η, s0, s1, es⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ (1 - η) * (E' c).F (f' t) (g' r) + η * (E' c).F (f' t') (g' r') = 0 := by
    refine ⟨-(E' c).F (f' t) (g' r) / ((E' c).F (f' t') (g' r') - (E' c).F (f' t) (g' r)), div_pos (by linarith) d, by rw [div_lt_one d]; linarith, ?_⟩
    field_simp; ring
  -- a sum of two terms >= 0
  have sum0 : ∀ {a b η : ℝ}, 0 < η → η < 1 → 0 ≤ a → 0 ≤ b → 0 ≤ (1 - η) * a + η * b ∧ ((1 - η) * a + η * b = 0 ↔ a = 0 ∧ b = 0) := by
    intro a b η t0 t1 ha hb
    have h1 := mul_nonneg (by linarith : 0 ≤ 1 - η) ha
    have h2 := mul_nonneg t0.le hb
    refine ⟨by linarith, fun h => ⟨(mul_eq_zero.1 (le_antisymm (by linarith) h1)).resolve_left (by linarith), (mul_eq_zero.1 (le_antisymm (by linarith) h2)).resolve_left t0.ne'⟩, ?_⟩
    rintro ⟨rfl, rfl⟩; ring
  have key : ∀ v, 0 ≤ (1 - η) * T (pt (f' t)) (pt (g' r)) (gvec n m f' g' E' v) + η * T (pt (f' t')) (pt (g' r')) (gvec n m f' g' E' v) ∧
      ((1 - η) * T (pt (f' t)) (pt (g' r)) (gvec n m f' g' E' v) + η * T (pt (f' t')) (pt (g' r')) (gvec n m f' g' E' v) = 0 ↔
        (1 - θ) * T (pt (f t)) (pt (g r)) (gvec n m f g E v) + θ * T (pt (f t')) (pt (g r')) (gvec n m f g E v) = 0) := by
    have sd : ∀ v : ZMod n ⊕ ZMod m, _ := fun v => side_same G G' ht hr v
    have sd' : ∀ v : ZMod n ⊕ ZMod m, _ := fun v => side_same G G' ht' hr' v
    rintro (i | j | c')
    · have x := sd (.inl i); have y := sd' (.inl i)
      simp only [Sum.elim_inl] at x y
      refine ⟨(sum0 s0 s1 x.2.1 y.2.1).1, ?_⟩
      rw [(sum0 s0 s1 x.2.1 y.2.1).2, (sum0 t0 t1 x.1 y.1).2, x.2.2, y.2.2]
    · have x := sd (.inr j); have y := sd' (.inr j)
      simp only [Sum.elim_inr] at x y
      refine ⟨(sum0 s0 s1 x.2.1 y.2.1).1, ?_⟩
      rw [(sum0 s0 s1 x.2.1 y.2.1).2, (sum0 t0 t1 x.1 y.1).2, x.2.2, y.2.2]
    · simp only [T_C, T_vec]
      by_cases hcc : c = c'
      · subst hcc
        exact ⟨es.ge, ⟨fun _ => e, fun _ => es⟩⟩
      · have x := G.nb0 c c' hcc t r hs hr hc
        have y := G.nb c c' hcc t t' r r' hs hs' hr hr' h1 h2 h3 h4 h5 hc
        have x' := G'.nb0 c c' hcc t r hs hr a0
        have y' := G'.nb c c' hcc t t' r r' hs hs' hr hr' h1 h2 h3 h4 h5 a0
        refine ⟨(sum0 s0 s1 x'.le y').1, ⟨fun k => absurd ((sum0 s0 s1 x'.le y').2.1 k).1 x'.ne', fun k => absurd ((sum0 t0 t1 x.le y).2.1 k).1 x.ne'⟩⟩
  refine ⟨(1 - η) • TL (pt (f' t)) (pt (g' r)) + η • TL (pt (f' t')) (pt (g' r')), fun v => ?_, fun v => ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, TL_apply, smul_eq_mul]; exact (key v).1
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, TL_apply, smul_eq_mul]; exact (key v).2

/-! ## The right part -/
theorem cvx {b x y : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 1) (hx : 0 < x) (hy : 0 < y) : 0 < (1 - b) * x + b * y := by
  rcases b0.eq_or_lt with k | k
  · rw [← k]; linarith
  · have := mul_pos k hy
    have := mul_nonneg (sub_nonneg.2 b1) hx.le
    linarith

/-- a cap that is > 0 at the four corners of a grid rectangle is > 0 in it -/
theorem mean_pos (w : Ell) {p q : ℝ × ℝ} {x0 x1 z0 z1 a b : ℝ} (hl : 0 ≤ w.la) (hm : 0 ≤ w.mu) (h1 : p.1 = (1 - a) * x0 + a * x1) (h2 : (1 - a) * x0 ^ 2 + a * x1 ^ 2 ≤ p.2)
    (h3 : q.1 = (1 - b) * z0 + b * z1) (h4 : (1 - b) * z0 ^ 2 + b * z1 ^ 2 ≤ q.2) (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1)
    (f0 : 0 < w.F x0 z0) (f1 : 0 < w.F x1 z0) (f2 : 0 < w.F x0 z1) (f3 : 0 < w.F x1 z1) : 0 < T p q w.vec := by
  refine lt_of_lt_of_le ?_ (cap_mean w hl hm h1 h2 h3 h4)
  have := cvx a0 a1 (cvx b0 b1 f0 f2) (cvx b0 b1 f1 f3)
  linarith

/-- on the right of the column n0-1 one point serves for both grids -/
theorem far_point [NeZero n] [NeZero m] (G : GridL n m n0 f g E) (G' : GridL n m n0 f' g E') (hc : ∀ t, n0 ≤ t + 2 → t < n → f t = f' t) (h0 : f 0 = f' 0)
    (hE : ∀ c, E c = E' c ∨ ∀ t r, n0 ≤ t + 2 → t < n → r < m → 0 < (E c).F (f t) (g r) ∧ 0 < (E' c).F (f' t) (g r))
    {p q : ℝ × ℝ} (hp : PG n f p) (hq : PG m g q) (hr : f (n0 - 1) ≤ p.1) (v : ZMod n ⊕ ZMod m ⊕ κ) :
    T p q (gvec n m f' g E' v) = T p q (gvec n m f g E v) ∨ (0 < T p q (gvec n m f' g E' v) ∧ 0 < T p q (gvec n m f g E v)) := by
  have h2 := G.h2
  have h3 := G.h3
  have hn := G.hn
  obtain ⟨t, a, ht, a0, a1, a2, a3⟩ := pg_chord G.hf G.hn hp
  obtain ⟨r, b, hr', b0, b1, b2, b3⟩ := pg_chord G.hg G.hm hq
  have mt := G.hf t (t + 1) (by omega) ht
  have p1 : p.1 ≤ f (t + 1) := by have := mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 mt.le); linarith
  have t2 : n0 ≤ t + 2 := by
    by_contra k
    have := G.hf (t + 1) (n0 - 1) (by omega) (by omega)
    linarith
  -- p is above the parabola
  have par : p.1 ^ 2 ≤ p.2 := by
    have e : (1 - a) * f t ^ 2 + a * f (t + 1) ^ 2 - p.1 ^ 2 = a * (1 - a) * (f (t + 1) - f t) ^ 2 := by rw [a2]; ring
    have := mul_nonneg (mul_nonneg a0 (sub_nonneg.2 a1)) (sq_nonneg (f (t + 1) - f t))
    linarith
  rcases v with i | j | c
  · rw [T_A, T_A]
    have hi := ZMod.val_lt i
    by_cases h1 : i.val + 1 < n
    · by_cases h4 : n0 ≤ i.val + 2
      · left; rw [sv_reg h1, sv_reg h1, hc _ h4 hi, hc _ (by omega) h1]
      · right
        have key : ∀ f1 : ℕ → ℝ, Inc1 n f1 → f1 (n0 - 1) ≤ p.1 → 0 < sv n f1 i.val p := by
          intro f1 inc le
          have m1 := inc i.val (i.val + 1) (by omega) h1
          have m2 := inc (i.val + 1) (n0 - 1) (by omega) (by omega)
          rw [sv_reg h1]
          have := mul_pos (by linarith : 0 < p.1 - f1 i.val) (by linarith : 0 < p.1 - f1 (i.val + 1))
          nlinarith
        exact ⟨key f' G'.hf (by rw [← hc _ (by omega) (by omega)]; exact hr), key f G.hf hr⟩
    · left; rw [sv_cl h1, sv_cl h1, hc _ (by omega) hi, h0]
  · left; rw [T_B, T_B]
  · rw [T_C, T_C]
    rcases hE c with e | e
    · left; rw [e]
    · right
      have x0 := hc t t2 (by omega)
      have x1 := hc (t + 1) (by omega) ht
      have c0 := e t r t2 (by omega) (by omega)
      have c1 := e (t + 1) r (by omega) ht (by omega)
      have c2 := e t (r + 1) t2 (by omega) hr'
      have c3 := e (t + 1) (r + 1) (by omega) ht hr'
      exact ⟨mean_pos (E' c) (G'.pos c).1.le (G'.pos c).2.le (by rw [← x0, ← x1]; exact a2) (by rw [← x0, ← x1]; exact a3) b2 b3 a0 a1 b0 b1 c0.2 c1.2 c2.2 c3.2,
        mean_pos (E c) (G.pos c).1.le (G.pos c).2.le a2 a3 b2 b3 a0 a1 b0 b1 c0.1 c1.1 c2.1 c3.1⟩

/-- THE LOCAL LATTICE LEMMA: each zero set of a form >= 0 of the first grid is a zero set of a form >= 0 of the second grid -/
theorem lattice_loc [NeZero n] [NeZero m] [Finite κ] (G : GridL n m n0 f g E) (G' : GridL n m n0 f' g E') (S : Same n m f g f' g E E')
    (hc : ∀ t, n0 ≤ t + 2 → t < n → f t = f' t) (hz : f 0 = f' 0)
    (hE : ∀ c, E c = E' c ∨ ∀ t r, n0 ≤ t + 2 → t < n → r < m → 0 < (E c).F (f t) (g r) ∧ 0 < (E' c).F (f' t) (g r)) (φ : Dual ℝ (Fin 5 → ℝ)) (h : ∀ v, 0 ≤ φ (gvec n m f g E v)) :
    ∃ φ' : Dual ℝ (Fin 5 → ℝ), (∀ v, 0 ≤ φ' (gvec n m f' g E' v)) ∧ ∀ v, φ' (gvec n m f' g E' v) = 0 ↔ φ (gvec n m f g E v) = 0 := by
  have hs : ∀ D : Dual ℝ (Fin 5 → ℝ), (∀ v, D (gvec n m f g E v) = 0) → D = 0 := by
    intro D hD
    by_contra k
    obtain ⟨c, p, q, c0, e⟩ := norm_form G k fun v => (hD v).ge
    obtain ⟨c', p', q', c0', e'⟩ := norm_form G (φ := -D) (neg_ne_zero.2 k) fun v => by rw [LinearMap.neg_apply, hD v, neg_zero]
    have x := LinearMap.congr_fun e (Pi.single 0 1)
    have x' := LinearMap.congr_fun e' (Pi.single 0 1)
    rw [LinearMap.smul_apply, TL_apply] at x x'
    rw [LinearMap.neg_apply] at x'
    simp [T] at x x'
    linarith
  refine cone_ind (gvec n m f g E) hs (fun Z => ∃ φ' : Dual ℝ (Fin 5 → ℝ), (∀ v, 0 ≤ φ' (gvec n m f' g E' v)) ∧ ∀ v, φ' (gvec n m f' g E' v) = 0 ↔ v ∈ Z) ?_ ?_ ?_ φ h
  · exact ⟨0, fun v => le_rfl, fun v => by simp⟩
  · rintro Z Z' ⟨a, a1, a2⟩ ⟨b, b1, b2⟩
    refine ⟨a + b, fun v => add_nonneg (a1 v) (b1 v), fun v => ?_⟩
    rw [LinearMap.add_apply, add_eq_zero_iff_of_nonneg (a1 v) (b1 v), a2, b2]; rfl
  · intro φ h0 h hr
    obtain ⟨k, p, q, k0, e⟩ := norm_form G h0 h
    have val : ∀ v, φ (gvec n m f g E v) = k * T p q (gvec n m f g E v) := fun v => by rw [e]; rfl
    have nn : ∀ v, 0 ≤ T p q (gvec n m f g E v) := fun v => nonneg_of_mul_nonneg_right (by rw [← val]; exact h v) k0
    have z : ∀ v, φ (gvec n m f g E v) = 0 ↔ T p q (gvec n m f g E v) = 0 := fun v => by rw [val, mul_eq_zero]; exact ⟨fun x => x.resolve_left k0.ne', Or.inr⟩
    have hp : PG n f p := fun t ht => by have := nn (.inl (t : ZMod n)); rwa [T_A, ZMod.val_natCast_of_lt ht] at this
    have hq : PG m g q := fun t ht => by have := nn (.inr (.inl (t : ZMod m))); rwa [T_B, ZMod.val_natCast_of_lt ht] at this
    have rk : Rk n m f g E p q := by
      intro D hD
      obtain ⟨c, hc⟩ := hr D fun v x => hD v ((z v).1 x)
      exact ⟨c * k, by rw [hc, e, smul_smul]⟩
    suffices H : ∃ φ' : Dual ℝ (Fin 5 → ℝ), (∀ v, 0 ≤ φ' (gvec n m f' g E' v)) ∧ ∀ v, φ' (gvec n m f' g E' v) = 0 ↔ T p q (gvec n m f g E v) = 0 by
      obtain ⟨φ', a, b⟩ := H
      exact ⟨φ', a, fun v => by rw [b]; exact (z v).symm⟩
    rcases le_or_gt (f (n0 - 1)) p.1 with hl | hl
    · refine ⟨TL p q, fun v => ?_, fun v => ?_⟩
      · rw [TL_apply]
        rcases far_point G G' hc hz hE hp hq hl v with e | e
        · rw [e]; exact nn v
        · exact e.1.le
      · rw [TL_apply]
        rcases far_point G G' hc hz hE hp hq hl v with e | e
        · rw [e]
        · exact ⟨fun x => absurd x e.1.ne', fun x => absurd x e.2.ne'⟩
    rcases extreme G hl hp hq rk with ⟨t, r, ht, hr', ep, eq⟩ | ⟨t, r, t', r', θ, c, ht, hr', ht', hr'', h1, h2, h3, h4, h5, t0, t1, ex, e0, ne⟩
    · replace ht := lt_of_lt_of_le ht G.h3
      refine ⟨TL (pt (f' t)) (pt (g r)), ?_, ?_⟩
      · rintro (i | j | c)
        · exact (side_same G G' ht hr' (.inl i)).2.1
        · exact (side_same G G' ht hr' (.inr j)).2.1
        · have := nn (.inr (.inr c))
          rw [ep, eq, T_C, T_vec] at this
          rw [TL_apply, T_C, T_vec]
          exact not_lt.1 fun x => absurd ((S c t r ht hr').1.2 x) (not_lt.2 this)
      · rintro (i | j | c)
        · rw [ep, eq]; exact (side_same G G' ht hr' (.inl i)).2.2.symm
        · rw [ep, eq]; exact (side_same G G' ht hr' (.inr j)).2.2.symm
        · rw [ep, eq, TL_apply, T_C, T_vec, T_C, T_vec]; exact (S c t r ht hr').2.symm
    · rcases lt_trichotomy ((E c).F (f t) (g r)) 0 with x | x | x
      · obtain ⟨φ', a, b⟩ := edge G G' S ht hr' ht' hr'' h1 h2 h3 h4 h5 t0 t1 e0 x
        exact ⟨φ', a, fun v => by rw [b, ex]⟩
      · rw [x, mul_zero, zero_add, mul_eq_zero] at e0
        exact absurd (x.trans (e0.resolve_left t0.ne').symm) ne
      · have y : (E c).F (f t') (g r') < 0 := by
          by_contra k
          have := mul_pos (sub_pos.2 t1) x
          have := mul_nonneg t0.le (not_lt.1 k)
          linarith
        obtain ⟨φ', a, b⟩ := edge G G' S ht' hr'' ht hr' h2 h1 h4 h3 (h5.imp Eq.symm Eq.symm) (θ := 1 - θ) (by linarith) (by linarith) (by linear_combination e0) y
        exact ⟨φ', a, fun v => by rw [b, ex]; constructor <;> intro x <;> linear_combination x⟩

end

end PT4.Cls.J
