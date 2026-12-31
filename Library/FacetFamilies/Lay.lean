/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FlagCounterexample.Layout
public import Library.Classes.Main
public import Library.NumberFields.ProjectiveUniqueness

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The conditions of PT4.Acn.Sys, with (I1) only at the real points x >= N1 (I1) and at the cells (column, integer row z >= M1) (I1z), give the conclusion PT4.Acn.Lay1.

The layout of the host with the weaker condition (I1), without the 500 lines of the layout proof.
The BOX is the set of the cells (x, z) with x a column < N1 and z < M1 an integer. By I1 and I1z a cap C i is <= 0 only at cells of the box (SysK.box).
(1) For each cell (x0, z0) of the box take the blocking cap A (x - x0)^2 + 2 (z - z0)^2 - 1. The set of columns is finite, so one A makes A (x - x0)^2 > 1 for all pairs of different columns (narrow). At a column and an integer row the blocking cap is < 0 at its own cell, > 0 at all others, and never 0 (blk_ne). It is > 0 at all real points with x >= N1 or z >= M1. So the blocking caps satisfy the system PT4.Acn.Sys, with no cap that must be known from its rim (blocks).
(2) The layout holds for the blocking caps, and for the host with no further cap. A cell that is valid for the blocking caps is outside the box, so it is valid for the caps C, and all C i are > 0 there (SysK.clear).
(3) Transfer to C. Columns, corners and ok1: from the host. rim_ok: a rim cell of C i is in the box, where no other cap is < 0 by (R), and the caps of the host are >= 0 by ok1; a rim cell of a host cap is valid for the blocking caps. off, row, colu, conn, dom, dom': each uses valid cells only, a valid cell of the blocking caps is one of C, and a domino cap has a rim cell, so it is a cap of the host. ker: for C i this is (I3); for a host cap it is the kernel statement for the blocking caps.

Notes on the statements. PT4.Acn.Sys, PT4.Acn.Lay1, ok, rim, cap, col, Cols are the definitions. SysK.ofOld: the old conditions give the new ones.

=== STATEMENTS
* SysK, ofOld, blocks, box, free, layoutK : THE LAYOUT WITH A WEAKER CONDITION (`layoutK`): if each further cap is > 0 at all real points (x, z) with x >= N1, and > 0 at each column x and each INTEGER row z >= M1 (the condition asks for all real x with z >= M1), and if the other conditions of the system PT4.Acn.Sys hold, then the conclusion PT4.Acn.Lay1 holds. The old conditions give the new ones (`SysK.ofOld`).
* narrow : One number A makes all blocking caps narrow
* blk_ne : a blocking cap is not zero at a column and an integer row
* blk_neg : The hole of the blocking cap of a cell
* clear : A cell that is valid for the blocking caps is outside the box: it is valid for the caps C, and all further caps are positive there.
-/

/-! # Facet families: lay

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Fg

export PT4.Arith (Inc)

export PT4.Arith (Good)

end PT4.Fg

open Module PT4.Red PT4.Red.Int PT4.Arith

namespace PT4.Fg

/-! ## 1. The weaker condition -/
/-- The conditions of `PT4.Acn.Sys` with a weaker (I1): a further cap is positive at all real points with x ≥ N1 (`I1`), and in the rows z ≥ M1 only at the columns and the integer rows (`I1z`). -/
structure SysK {ι : Type} (N1 M1 : ℕ) (X : Finset ℝ) (C : ι → Ell) (K : ι → Prop) : Prop where
  hX : ∀ x ∈ X, 0 < x ∧ x < N1 ∧ ∀ k : ℤ, x ≠ k
  ell : ∀ i, 0 < (C i).la ∧ 0 < (C i).mu
  I1 : ∀ i, ∀ x z : ℝ, (N1 : ℝ) ≤ x → 0 < (C i).F x z
  I1z : ∀ i, ∀ x ∈ Cols N1 X, ∀ z : ℕ, M1 ≤ z → 0 < (C i).F x z
  R : ∀ i j, ∀ x ∈ Cols N1 X, ∀ z : ℕ, z ≤ M1 → (C i).F x z = 0 → 0 ≤ (C j).F x z
  I3 : ∀ i, K i → ∀ e : Fin 5 → ℝ, (∀ x ∈ Cols N1 X, ∀ z : ℕ, z ≤ M1 → (C i).F x z = 0 → e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2 = 0) →
    ∃ k : ℝ, ∀ x z : ℝ, e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2 = k * (C i).F x z

/-- the old condition gives the new one -/
theorem SysK.ofOld {ι : Type} {N1 M1 : ℕ} {X : Finset ℝ} {C : ι → Ell} {K : ι → Prop} (h : PT4.Acn.Sys N1 M1 X C K) : SysK N1 M1 X C K :=
  ⟨h.hX, h.ell, fun i x z a => h.I1 i x z (Or.inl a), fun i x _ z a => h.I1 i x z (Or.inr (by exact_mod_cast a)), h.R, h.I3⟩

/-! ## 2. Blocking caps: one hole at each cell of the box, no rim cell at all -/
/-- the cells of the box: columns < N1, rows < M1 -/
def Bx (N1 M1 : ℕ) (X : Finset ℝ) : Type := {p : ℝ × ℕ // p.1 ∈ Cols N1 X ∧ p.1 < N1 ∧ p.2 < M1}

/-- the blocking cap A (x-x0)^2 + 2 (z-z0)^2 - 1 -/
def blk (A : ℝ) {N1 M1 : ℕ} {X : Finset ℝ} (p : Bx N1 M1 X) : Ell := ⟨A, 2, 1, p.1.1, p.1.2⟩

/-- one number A makes all blocking caps narrow -/
theorem narrow (N1 : ℕ) (X : Finset ℝ) : ∃ A : ℝ, 0 < A ∧ ∀ a ∈ Cols N1 X, ∀ b ∈ Cols N1 X, a ≠ b → 1 < A * (a - b) ^ 2 := by
  have fin : (Cols N1 X).Finite := by
    refine (X.finite_toSet.union ((Set.finite_Iic N1).image fun k : ℕ => (k : ℝ))).subset ?_
    rintro x (h | ⟨k, hk, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k, hk, rfl⟩
  obtain ⟨B, hB⟩ := ((fin.prod fin).image fun p : ℝ × ℝ => 1 / (p.1 - p.2) ^ 2).bddAbove
  refine ⟨max B 0 + 1, by positivity, fun a ha b hb ne => ?_⟩
  have h : 1 / (a - b) ^ 2 ≤ B := hB ⟨(a, b), ⟨ha, hb⟩, rfl⟩
  have p : 0 < (a - b) ^ 2 := by have := sub_ne_zero.2 ne; positivity
  rw [← div_lt_iff₀ p]
  linarith [le_max_left B 0]

section

variable {ι : Type} {N1 M1 : ℕ} {X : Finset ℝ} {C : ι → Ell} {K : ι → Prop}

/-- a blocking cap is not zero at a column and an integer row -/
theorem blk_ne {A : ℝ} (hA : ∀ a ∈ Cols N1 X, ∀ b ∈ Cols N1 X, a ≠ b → 1 < A * (a - b) ^ 2) (p : Bx N1 M1 X) {x : ℝ} (hx : x ∈ Cols N1 X) (z : ℕ) : (blk A p).F x z ≠ 0 := by
  intro h
  simp only [blk, Ell.F] at h
  by_cases e : x = p.1.1
  · rw [e] at h
    have k : 2 * ((z : ℝ) - p.1.2) ^ 2 = 1 := by linear_combination h
    have k' : 2 * ((z : ℤ) - p.1.2) ^ 2 = 1 := by exact_mod_cast k
    omega
  · have := hA x hx _ p.2.1 e
    nlinarith [sq_nonneg ((z : ℝ) - p.1.2)]

/-- the blocking caps form a system of the kind, with no cap that must be known from its rim -/
theorem blocks (hg : Good N1 X) {A : ℝ} (A0 : 0 < A) (hA : ∀ a ∈ Cols N1 X, ∀ b ∈ Cols N1 X, a ≠ b → 1 < A * (a - b) ^ 2) :
    PT4.Acn.Sys N1 M1 X (blk A : Bx N1 M1 X → Ell) fun _ => False where
  hX := hg
  ell := fun _ => ⟨A0, two_pos⟩
  I1 := by
    intro p x z h
    simp only [blk, Ell.F]
    rcases h with h | h
    · have b := hA (N1 : ℝ) (Or.inr ⟨N1, le_rfl, rfl⟩) _ p.2.1 p.2.2.1.ne'
      have c := p.2.2.1
      have : (N1 - p.1.1) ^ 2 ≤ (x - p.1.1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith [sq_nonneg (z - p.1.2), mul_le_mul_of_nonneg_left this A0.le]
    · have c : (p.1.2 : ℝ) + 1 ≤ M1 := by exact_mod_cast p.2.2.2
      nlinarith [mul_nonneg A0.le (sq_nonneg (x - p.1.1))]
  R := fun i _ x hx z _ h => absurd h (blk_ne hA i hx z)
  I3 := fun _ h => h.elim

/-- a further cap is ≤ 0 only at cells of the box -/
theorem SysK.box (h : SysK N1 M1 X C K) {i : ι} {t r : ℕ} (ht : t < nn N1 X) (k : (C i).F (col N1 X t) r ≤ 0) : col N1 X t ∈ Cols N1 X ∧ col N1 X t < N1 ∧ r < M1 := by
  have a : col N1 X t < N1 := by by_contra q; exact absurd (h.I1 i _ r (not_lt.1 q)) (not_lt.2 k)
  have b := cols_small h.hX ht a.le
  exact ⟨b, a, by by_contra q; exact absurd (h.I1z i _ b r (not_lt.1 q)) (not_lt.2 k)⟩

/-- the hole of the blocking cap of a cell -/
theorem blk_neg (A : ℝ) (p : Bx N1 M1 X) : (blk A p).F p.1.1 (p.1.2 : ℝ) < 0 := by simp [blk, Ell.F]

/-- a further cap and a cap of the host are not both ≤ 0 at a cell -/
theorem SysK.free (h : SysK N1 M1 X C K) (i : ι) (d : {c : Ix0 // c.Ok N1 M1 X.card}) {t : ℕ} (ht : t < nn N1 X) (r : ℕ) (a : (C i).F (col N1 X t) r ≤ 0) : 0 < (cap0 N1 M1 X d.1).F (col N1 X t) r := by
  obtain ⟨A, A0, hA⟩ := narrow N1 X
  obtain ⟨b1, b2, b3⟩ := h.box ht a
  by_contra k
  exact PT4.Acn.mix (blocks (M1 := M1) h.hX A0 hA) ⟨(col N1 X t, r), b1, b2, b3⟩ d ht r (blk_neg A _).le (not_lt.1 k)

/-! ## 3. Three domino caps, when cells and caps change -/
theorem three_mono {n m : ℕ} {κ κ' : Type} {ok ok' : ZMod n → ZMod m → Prop} {rim : κ → ZMod n → ZMod m → Prop} {rim' : κ' → ZMod n → ZMod m → Prop} (h : ∀ i j, ok i j → ok' i j)
    (g : ∀ c i j, rim c i j → ∃ c', ∀ i j, rim c i j → rim' c' i j) {j : ZMod m} (T : Three ok rim j) : Three ok' rim' j := by
  have D : ∀ c i, Dom ok rim c i j → ∃ c', Dom ok' rim' c' i j := by
    rintro c i ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, t, c1, c2, c3⟩
    obtain ⟨c', q⟩ := g c _ _ b1
    exact ⟨c', ⟨h _ _ a1, h _ _ a2, h _ _ a3, h _ _ a4⟩, ⟨q _ _ b1, q _ _ b2, q _ _ b3, q _ _ b4⟩, t, h _ _ c1, q _ _ c2, c3⟩
  obtain ⟨c1, c2, c3, i1, i2, i3, d1, d2, d3, a⟩ := T
  obtain ⟨c1', d1'⟩ := D c1 i1 d1
  obtain ⟨c2', d2'⟩ := D c2 i2 d2
  obtain ⟨c3', d3'⟩ := D c3 i3 d3
  exact ⟨c1', c2', c3', i1, i2, i3, d1', d2', d3', a⟩

/-! ## 4. The layout -/
/-- the caps of the host alone -/
def noc : Empty → Ell := fun e => e.elim

theorem noc_sys (hg : Good N1 X) (K : Empty → Prop) : PT4.Acn.Sys N1 M1 X noc K :=
  ⟨hg, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩

/-- A cell that is valid for the blocking caps is outside the box: it is valid for the caps C, and all further caps are positive there. -/
theorem SysK.clear (h : SysK N1 M1 X C K) (A : ℝ) {t : ZMod (nn N1 X)} {r : ZMod (mm M1)} (o : ok N1 M1 X (blk A : Bx N1 M1 X → Ell) t r) :
    ok N1 M1 X C t r ∧ ∀ i, 0 < (C i).F (col N1 X t.val) (r.val : ℝ) := by
  have out : ∀ i, 0 < (C i).F (col N1 X t.val) (r.val : ℝ) := by
    intro i
    by_contra k
    obtain ⟨b1, b2, b3⟩ := h.box (ZMod.val_lt t) (not_lt.1 k)
    exact absurd (o (.inl ⟨(col N1 X t.val, r.val), b1, b2, b3⟩)) (not_le.2 (blk_neg A _))
  refine ⟨?_, out⟩
  rintro (i | d)
  · exact (out i).le
  · exact o (.inr d)

/-- THE LAYOUT WITH THE WEAKER CONDITION -/
theorem layoutK (h : SysK N1 M1 X C K) : PT4.Acn.Lay1 N1 M1 X C K := by
  have hg : Good N1 X := h.hX
  obtain ⟨A, A0, hA⟩ := narrow N1 X
  have L := PT4.Acn.layout (blocks (M1 := M1) hg A0 hA)
  have E := PT4.Acn.layout (noc_sys (N1 := N1) (M1 := M1) hg fun _ => False)
  have out := fun t r o => (h.clear A (t := t) (r := r) o).2
  have up := fun t r o => (h.clear A (t := t) (r := r) o).1
  -- a blocking cap has no rim cell
  have norim : ∀ (p : Bx N1 M1 X) t r, ok N1 M1 X (blk A : Bx N1 M1 X → Ell) t r → ¬ rim N1 M1 X (blk A : Bx N1 M1 X → Ell) (.inl p) t r := by
    intro p t r _ k
    have k : (blk A p).F (col N1 X t.val) (r.val : ℝ) = 0 := k
    have S := SysK.ofOld (blocks (M1 := M1) hg A0 hA)
    exact blk_ne hA p (S.box (ZMod.val_lt t) k.le).1 _ k
  have tr : ∀ (c : Kap (Bx N1 M1 X) N1 M1 X) t r, rim N1 M1 X (blk A : Bx N1 M1 X → Ell) c t r → ∃ c' : Kap ι N1 M1 X, ∀ t r, rim N1 M1 X (blk A : Bx N1 M1 X → Ell) c t r → rim N1 M1 X C c' t r := by
    rintro (p | d) t r k
    · exact absurd k (norim p t r (L.rim_ok _ t r k))
    · exact ⟨.inr d, fun _ _ q => q⟩
  have has : ∀ R, HasRim N1 M1 X noc R → HasRim N1 M1 X C R := by
    rintro R ⟨e | d, q⟩
    · exact e.elim
    · exact ⟨.inr d, q⟩
  have ok1 : ∀ t r, col N1 X t.val ∈ Cols N1 X → r.val ≤ M1 → (∀ i, 0 ≤ (C i).F (col N1 X t.val) (r.val : ℝ)) → ok N1 M1 X C t r := by
    rintro t r a b c (i | d)
    · exact c i
    · exact E.ok1 t r a b (fun i => i.elim) (.inr d)
  refine ⟨E.mono, E.mem, E.surj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ok1, ?_, ?_, ?_, ?_, has _ E.capL1, has _ E.capL2, has _ E.capL3⟩
  · rintro (i | d) t r k
    · have k : (C i).F (col N1 X t.val) (r.val : ℝ) = 0 := k
      obtain ⟨b1, -, b3⟩ := h.box (ZMod.val_lt t) k.le
      exact ok1 t r b1 b3.le fun j => h.R i j _ b1 _ b3.le k
    · exact up t r (L.rim_ok (.inr d) t r k)
  · rintro (i | d)
    · obtain ⟨t, o, -⟩ := L.row 0 0 0
      exact ⟨t, 0, up _ _ o, (out _ _ o i).ne'⟩
    · obtain ⟨t, r, o, k⟩ := L.off (.inr d)
      exact ⟨t, r, up _ _ o, k⟩
  · intro r a b
    obtain ⟨t, o, k⟩ := L.row r a b
    exact ⟨t, up _ _ o, k⟩
  · intro t a b
    obtain ⟨r, o, k⟩ := L.colu t a b
    exact ⟨r, up _ _ o, k⟩
  · obtain ⟨j₀, q⟩ := L.dom
    exact ⟨j₀, fun j a b c => three_mono up tr (q j a b c)⟩
  · obtain ⟨j₀, q⟩ := L.dom'
    exact ⟨j₀, fun j a b c => three_mono (fun r t => up t r) (fun c r t k => by obtain ⟨c', q⟩ := tr c t r k; exact ⟨c', fun r t => q t r⟩) (q j a b c)⟩
  · exact fun a b k => L.conn a b fun t r o => k t r (up t r o)
  · rintro (i | d) hc e k
    · obtain ⟨l, hl⟩ := h.I3 i hc e fun x hx z hz hF => by
        obtain ⟨t, ht, rfl⟩ := col_surj hg (x := x) (hx.imp_right fun ⟨a, a1, a2⟩ => ⟨a, by omega, a2⟩)
        have hz' : z < mm M1 := by simp only [mm]; omega
        have q := k (t : ZMod (nn N1 X)) (z : ZMod (mm M1)) (by
          show (C i).F (col N1 X _) _ = 0
          rw [vt ht, vr hz']; exact hF)
        simp only [TT, PT4.Red.T, pt, vt ht, vr hz'] at q
        linarith
      refine ⟨l, ?_⟩
      simp only [Ell.F] at hl
      have k0 := hl 0 0; have k1 := hl 1 0; have k2 := hl (-1) 0; have k3 := hl 0 1; have k4 := hl 0 (-1)
      ext j
      fin_cases j <;> simp only [cap, Ell.vec, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · linear_combination k0
      · linear_combination (k1 - k2) / 2
      · linear_combination (k1 + k2) / 2 - k0
      · linear_combination (k3 - k4) / 2
      · linear_combination (k3 + k4) / 2 - k0
    · exact L.ker (.inr d) trivial e k
  · intro i a b; obtain ⟨j, c, d, q⟩ := E.capD i a b; exact ⟨j, c, d, has _ q⟩
  · intro i a b; obtain ⟨j, c, d, q⟩ := E.capX i a b; exact ⟨j, c, d, has _ q⟩
  · intro i a b; obtain ⟨j, c, d, q⟩ := E.capD' i a b; exact ⟨j, c, d, has _ q⟩
  · intro i a b; obtain ⟨j, c, d, q⟩ := E.capX' i a b; exact ⟨j, c, d, has _ q⟩

end

end PT4.Fg
