/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyDim.Rim
public import Library.FacetEveryDimension.Link
public import Library.FacetEveryDimension.HostRank

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
ONE MEMBER IN THE HOST: the base of part 7 with the regular caps, the linking caps and the facet vectors of one member.

Notes on the statements. For every r. No cited theorem.

=== STATEMENTS
* BH, rim_at, lnk_at : Here d = r + 4 and the vectors are in R^(r+5), for any r >= 0. The regular window of one member stands in the box of its base (`BH`): for each point at which a cap meets a moving column (`rim_at`) and for the named points of each linking cap (`lnk_at`) the base has a valid cell with this point.
* rz_bd : The rows of the rim cells are integers between W and hh in absolute value
* L_lnk : L at the cells of a linking cap: radius 2 on the levels with s_l = 0, radius 1 on the levels with s_l = 1
* pos_of : a form of the window that is >= 0 on L is >= 0 on the whole list
* pos_in : Well inside, all vectors of the base are > 0
* cell_at : a cell of the window as a cell of the base
-/

/-! # Facet family dim: host rank

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Fdm.W

open PT4.Dm PT4.Dm.W

open PT4.Dim (F5 FF Ix Base)

open PT4.Dim.K (GoodK)

open PT4.Dim.Lay (slp lnk slp_sum cellF cellF_apply circ sq circ_ind link_known)

open PT4.Cls (Inc1 sv sv_reg sv_cl PG sv_pt pg_pt Grid)

open PT4.Arith (pt side Ell)

open PT4.Fb (Emb)

open PT4.Red (T)

section

variable {r nb : ℕ} {J C : Type} {d : Pd r J} {A : Dat r J nb} {W Δ B : ℕ} {q : J → C}

variable {D : J → ℝ} {G : C → FF r}

/-- PLACE -/
theorem place (P : Par d A W Δ B) (hD : Hts Δ D) (s01 : ∀ j i, 0 < d.s j i ∧ d.s j i < 1) (hG : ∀ c, Bd W (G c)) {p q : ℝ × ℝ} {τ : Fin r → ℝ} (hp : p.1 ^ 2 ≤ p.2) (hq : q.1 ^ 2 ≤ q.2)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1) (a : Kp r J ⊕ C) (k : pnt p q τ (wL d A D G a) ≤ 0) : p.2 < (A.hh : ℝ) ^ 2 ∧ q.2 < (A.hh : ℝ) ^ 2 := by
  obtain ⟨b1, b2, b3, b4⟩ := big P
  have Δ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have B0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  rcases a with (⟨j, i⟩ | l) | c
  · exact ycap_place P (hD j).1 (hD j).2 (s01 j) i hτ hp hq k
  · have hM : (A.ka : ℝ) ≤ A.M l := by exact_mod_cast P.hM l
    have hM2 : (A.M l : ℝ) + 10 ≤ A.hh := by exact_mod_cast P.hh2 l
    have e : pnt p q τ (lnk (A.M l) l.1) = (p.1 - A.M l) ^ 2 + (p.2 - p.1 ^ 2) + q.2 - 4 + 3 * τ l.1 := by
      rw [lnk_circ, pnt_apply]
      have : ∑ j, τ j * ((3 : ℝ) • (Pi.single l.1 1 : Fin r → ℝ)) j = 3 * τ l.1 := by
        rw [Finset.sum_eq_single l.1]
        · simp; ring
        · intro i _ h; simp [h]
        · intro h; exact absurd (Finset.mem_univ l.1) h
      rw [this]; simp only [circ, T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have k : pnt p q τ (lnk (A.M l) l.1) ≤ 0 := k
    rw [e] at k
    have t := (hτ l.1).1
    have q0 := (sq_nonneg q.1).trans hq
    have x := abs_le.1 (abs_le_of_sq_le_sq (show (p.1 - A.M l) ^ 2 ≤ 2 ^ 2 by linarith) (by norm_num))
    constructor
    · have : p.1 ^ 2 ≤ ((A.M l : ℝ) + 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      have : ((A.M l : ℝ) + 10) ^ 2 ≤ (A.hh : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hM2 2
      nlinarith [sq_nonneg (p.1 - A.M l)]
    · nlinarith [sq_nonneg (p.1 - A.M l)]
  · have Wh : (W : ℝ) ^ 2 ≤ (A.hh : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    constructor
    · by_contra h; exact absurd (bd_far (hG c) b1 hp hq hτ (Or.inl (Wh.trans (not_lt.1 h)))) (not_lt.2 k)
    · by_contra h; exact absurd (bd_far (hG c) b1 hp hq hτ (Or.inr (Wh.trans (not_lt.1 h)))) (not_lt.2 k)

theorem rho_big (P : Par d A W Δ B) : (W : ℝ) + B + 5 ≤ A.ρ := by
  have S := P.sz ⟨0, by omega⟩
  have := S.rE; have := S.E2
  have Δ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  linarith

/-- the rows of the rim cells are integers between W and hh in absolute value -/
theorem rz_bd (P : Par d A W Δ B) (j : J) (i : Fin (r + 2)) (k : Fin 6) : (W : ℝ) ^ 2 ≤ rz d A j i k ^ 2 ∧ -(A.hh : ℝ) < rz d A j i k ∧ rz d A j i k < A.hh ∧ ∃ w : ℤ, rz d A j i k = w := by
  obtain ⟨b1, b2, b3, b4⟩ := big P
  have rb := rho_big P
  have W0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have B0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have bv : |(d.v j : ℝ)| ≤ B := by exact_mod_cast P.bv j
  have bv := abs_le.1 bv
  have S := P.sz i
  obtain ⟨r2, r3, -⟩ := S.r4
  have k2 := S.ka1.2.1
  have e2 : (ek k : ℝ) ≤ 2 := by exact_mod_cast ek_le k
  have e0 : (0 : ℝ) ≤ ek k := Nat.cast_nonneg _
  unfold rz rrow Rr
  rcases sgn_c i with s | s <;> rw [s]
  · refine ⟨?_, by linarith, by linarith, d.v j + (ek k - 105 * A.ρ ^ 2), by push_cast; ring⟩
    rw [← neg_sq (_ + _)]; exact pow_le_pow_left₀ W0 (by linarith) 2
  · refine ⟨?_, by linarith, by linarith, d.v j - (ek k - 105 * A.ρ ^ 2), by push_cast; ring⟩
    exact pow_le_pow_left₀ W0 (by linarith) 2

/-- L at a rim cell -/
theorem L_rim (P : Par d A W Δ B) (hD : Hts Δ D) (sep : ∀ j j', j ≠ j' → 3 ≤ |d.u j - d.u j'|) (s01 : ∀ j i, 0 < d.s j i ∧ d.s j i < 1) (hG : ∀ c, Bd W (G c)) (j : J) (i : Fin (r + 2)) (k : Fin 6) {τ : Fin r → ℝ}
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1) (hs : ∑ l, slp r i l * τ l = dk k) (a : Kp r J ⊕ C) :
    0 ≤ pnt (rx d A D j i k, rx d A D j i k ^ 2) (rz d A j i k, rz d A j i k ^ 2) τ (wL d A D G a) ∧ (a ≠ .inl (.inl (j, i)) → 0 < pnt (rx d A D j i k, rx d A D j i k ^ 2) (rz d A j i k, rz d A j i k ^ 2) τ (wL d A D G a)) := by
  obtain ⟨b1, b2, b3, b4⟩ := big P
  have rb := rho_big P
  have W0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have Δ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have B0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have bu : |(d.u j : ℝ)| ≤ B := by exact_mod_cast P.bu j
  have bv : |(d.v j : ℝ)| ≤ B := by exact_mod_cast P.bv j
  have bu := abs_le.1 bu; have bv := abs_le.1 bv
  have hx : (d.u j : ℝ) < rx d A D j i k ∧ rx d A D j i k < d.u j + 1 / 2 := mcol_bd P (hD j).1 (hD j).2 (s01 j) i k
  have str : a ≠ .inl (.inl (j, i)) → 0 < pnt (rx d A D j i k, rx d A D j i k ^ 2) (rz d A j i k, rz d A j i k ^ 2) τ (wL d A D G a) := fun ne => by
    rcases a with (⟨j', i'⟩ | l) | c
    · by_cases h : j' = j
      · subst h
        exact (ycap_cell P (hD j').1 (hD j').2 (s01 j') i i' k hτ hs rfl rfl).2 fun e => ne (by rw [e])
      · refine ycap_far P (hD j').1 (hD j').2 (s01 j') i' hτ le_rfl le_rfl (Or.inl ?_)
        have : (3 : ℝ) ≤ |(d.u j : ℝ) - d.u j'| := by exact_mod_cast sep j j' (Ne.symm h)
        show 1 / 2 ≤ |rx d A D j i k - d.u j'|
        rcases abs_cases ((d.u j : ℝ) - d.u j') with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at this
        · exact le_trans (by linarith) (le_abs_self _)
        · exact le_trans (by linarith) (neg_le_abs _)
    · have hM : (A.ka : ℝ) ≤ A.M l := by exact_mod_cast P.hM l
      exact lnk_in le_rfl le_rfl (hτ l.1).1 (by show 2 < (A.M l : ℝ) - rx d A D j i k; linarith)
    · refine bd_far (hG c) b1 le_rfl le_rfl hτ (Or.inr ?_)
      exact (rz_bd P j i k).1
  refine ⟨?_, str⟩
  by_cases h : a = .inl (.inl (j, i))
  · rw [h]; exact ((ycap_cell P (hD j).1 (hD j).2 (s01 j) i i k hτ hs rfl rfl).1 rfl).ge
  · exact (str h).le

/-- L at the cells of a linking cap: radius 2 on the levels with s_l = 0, radius 1 on the levels with s_l = 1 -/
theorem L_lnk (P : Par d A W Δ B) (hD : Hts Δ D) (s01 : ∀ j i, 0 < d.s j i ∧ d.s j i < 1) (hG : ∀ c, Bd W (G c)) (l : Fin r × Bool) (i : Fin 4) {R : ℝ} {τ : Fin r → ℝ} (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1)
    (hR : R = 2 ∧ τ l.1 = 0 ∨ R = 1 ∧ τ l.1 = 1) (a : Kp r J ⊕ C) :
    0 ≤ pnt ((sq (A.M l) 0 R i).1, (sq (A.M l) 0 R i).1 ^ 2) ((sq (A.M l) 0 R i).2, (sq (A.M l) 0 R i).2 ^ 2) τ (wL d A D G a) ∧
      (a = .inl (.inr l) → pnt ((sq (A.M l) 0 R i).1, (sq (A.M l) 0 R i).1 ^ 2) ((sq (A.M l) 0 R i).2, (sq (A.M l) 0 R i).2 ^ 2) τ (wL d A D G a) = 0) := by
  obtain ⟨b1, b2, b3, b4⟩ := big P
  have Δ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have B0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hM : (A.ka : ℝ) ≤ A.M l := by exact_mod_cast P.hM l
  have R0 : 0 ≤ R ∧ R ≤ 2 := by rcases hR with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> norm_num
  obtain ⟨e1, e2, e3⟩ := sq_pts (A.M l) R R0.1 i
  have own : pnt ((sq (A.M l) 0 R i).1, (sq (A.M l) 0 R i).1 ^ 2) ((sq (A.M l) 0 R i).2, (sq (A.M l) 0 R i).2 ^ 2) τ (lnk (A.M l) l.1) = 0 := by
    rw [lnk_cell, e1]; rcases hR with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e, h] <;> norm_num
  rcases a with (⟨j', i'⟩ | l') | c
  · have bu : |(d.u j' : ℝ)| ≤ B := by exact_mod_cast P.bu j'
    have bu := abs_le.1 bu
    refine ⟨(ycap_far P (hD j').1 (hD j').2 (s01 j') i' hτ le_rfl le_rfl (Or.inl ?_)).le, fun h => by simp at h⟩
    show 1 / 2 ≤ |(sq (A.M l) 0 R i).1 - d.u j'|
    exact le_trans (by linarith) (le_abs_self _)
  · by_cases h : l' = l
    · subst h; exact ⟨own.ge, fun _ => own⟩
    · refine ⟨?_, fun e => absurd (by simpa using e) h⟩
      show 0 ≤ pnt _ _ τ (lnk (A.M l') l'.1)
      rw [lnk_cell]
      have s := P.sepM l l' (Ne.symm h)
      have s : (5 : ℝ) ≤ |(A.M l : ℝ) - A.M l'| := by exact_mod_cast s
      have t := (hτ l'.1).1
      have : 3 ^ 2 ≤ ((sq (A.M l) 0 R i).1 - A.M l') ^ 2 := by
        rcases abs_cases ((A.M l : ℝ) - A.M l') with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at s
        · exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
        · rw [← neg_sq ((sq (A.M l) 0 R i).1 - A.M l')]; exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
      nlinarith [sq_nonneg (sq (A.M l) 0 R i).2]
  · refine ⟨(bd_far (hG c) b1 le_rfl le_rfl hτ (Or.inl ?_)).le, fun h => by simp at h⟩
    show (W : ℝ) ^ 2 ≤ (sq (A.M l) 0 R i).1 ^ 2
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2

variable {n m a0 c0 : ℕ} {κ : Type} {f g : ℕ → ℝ} {E : κ → Ell} {ok : ZMod n → ZMod m → Prop}

/-- the window sits in the base -/
structure BH (d : Pd r J) (A : Dat r J nb) (D : J → ℝ) (n m a0 c0 : ℕ) (f g : ℕ → ℝ) (E : κ → Ell) (ok : ZMod n → ZMod m → Prop) : Prop where
  emb : Emb n m nb (2 * A.hh + 1) a0 c0 f g (fw d A D) (gw A) E (fun e : Empty => (e.elim : Ell))
  good : GoodK (gbase n m f g E ok)
  dist : (gbase n m f g E ok).Dist
  av : ∀ t c, ok t c → (A.hh : ℝ) < |f t.val| ∨ (A.hh : ℝ) < |g c.val|

/-- a point of the window -/
structure Wp (d : Pd r J) (A : Dat r J nb) (D : J → ℝ) (p q : ℝ × ℝ) (τ : Fin r → ℝ) : Prop where
  p1 : PG nb (fw d A D) p
  q1 : PG (2 * A.hh + 1) (gw A) q
  p2 : p.2 < (A.hh : ℝ) ^ 2
  q2 : q.2 < (A.hh : ℝ) ^ 2
  t : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1

theorem cl_p (P : Par d A W Δ B) (hD : Hts Δ D) (s01 : ∀ j i, 0 < d.s j i ∧ d.s j i < 1) {p : ℝ × ℝ} (h : p.2 < (A.hh : ℝ) ^ 2) : 0 < sv nb (fw d A D) (nb - 1) p := by
  obtain ⟨e0, e1⟩ := fw_ends s01 P hD
  have := (nb3 P).1
  rw [sv_cl (by omega), e0, e1]; nlinarith

/-- a form of the window that is >= 0 on L is >= 0 on the whole list -/
theorem pos_of (P : Par d A W Δ B) (hD : Hts Δ D) (s01 : ∀ j i, 0 < d.s j i ∧ d.s j i < 1) (H : BH d A D n m a0 c0 f g E ok) {p q : ℝ × ℝ} {τ : Fin r → ℝ} (w : Wp d A D p q τ)
    (hL : ∀ a, 0 ≤ pnt p q τ (wL d A D G a)) (i) : 0 ≤ pnt p q τ ((gbase n m f g E ok).vec (wL d A D G) i) := by
  obtain ⟨n3, m3⟩ := nb3 P
  have : NeZero n := ⟨by have := H.good.hn; omega⟩
  have : NeZero m := ⟨by have := H.good.hm; omega⟩
  obtain ⟨S1, S2⟩ := H.emb.sides (fw_inc P hD) n3 gw_inc m3 w.p1 w.q1 (cl_p P hD s01 w.p2) (cl_q w.q2)
  rw [pnt_vec]
  rcases i with i | i | k | j | j | i
  · have a := S1 _ (ZMod.val_lt i)
    show 0 ≤ sv n f i.val p
    split_ifs at a with l
    · rw [a]; exact w.p1 _ (by omega)
    · exact a.le
  · have a := S2 _ (ZMod.val_lt i)
    show 0 ≤ sv m g i.val q
    split_ifs at a with l
    · rw [a]; exact w.q1 _ (by omega)
    · exact a.le
  · exact (H.emb.pos (fw_inc P hD) n3 gw_inc m3 k w.p1 w.q1).le
  · exact (w.t j).1
  · exact sub_nonneg.2 (w.t j).2
  · exact hL i

/-- well inside, all vectors of the base are > 0 -/
theorem pos_in (P : Par d A W Δ B) (hD : Hts Δ D) (s01 : ∀ j i, 0 < d.s j i ∧ d.s j i < 1) (H : BH d A D n m a0 c0 f g E ok) {φ : Dual ℝ (FF r)} (h : InnP W φ) (i) (hi : ∀ c, i ≠ .l (.inr c)) :
    0 < φ ((gbase n m f g E ok).vec (wL d A D G) i) := by
  obtain ⟨n3, m3⟩ := nb3 P
  obtain ⟨b1, b2, b3, b4⟩ := big P
  have Δ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have B0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have Wh : (W : ℝ) ^ 2 ≤ (A.hh : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have : NeZero n := ⟨by have := H.good.hn; omega⟩
  have : NeZero m := ⟨by have := H.good.hm; omega⟩
  obtain ⟨h0, p, q, τ, e, h1, h2, h3, h4, h5⟩ := h
  have p2 := h3.trans_le Wh; have q2 := h4.trans_le Wh
  have sp : ∀ t < nb, 0 < sv nb (fw d A D) t p := fun t ht => side_in s01 P hD h1 p2 ht
  have sq : ∀ t < 2 * A.hh + 1, 0 < sv (2 * A.hh + 1) (gw A) t q := fun t ht => row_in q2 (fun c _ => by rw [gw_s]; nlinarith [sq_nonneg (2 * q.1 - gw A c - (gw A c + 1))]) ht
  obtain ⟨S1, S2⟩ := H.emb.sides (fw_inc P hD) n3 gw_inc m3 (fun t ht => (sp t ht).le) (fun t ht => (sq t ht).le) (cl_p P hD s01 p2) (cl_q q2)
  rw [e, LinearMap.smul_apply, smul_eq_mul]
  refine mul_pos h0 ?_
  rcases i with i | i | k | j | j | (i | c)
  · rw [pnt_vec]
    have a := S1 _ (ZMod.val_lt i)
    show 0 < sv n f i.val p
    split_ifs at a with l
    · rw [a]; exact sp _ (by omega)
    · exact a
  · rw [pnt_vec]
    have a := S2 _ (ZMod.val_lt i)
    show 0 < sv m g i.val q
    split_ifs at a with l
    · rw [a]; exact sq _ (by omega)
    · exact a
  · rw [pnt_vec]; exact H.emb.pos (fw_inc P hD) n3 gw_inc m3 k (fun t ht => (sp t ht).le) fun t ht => (sq t ht).le
  · rw [pnt_vec]; exact (h5 j).1
  · rw [pnt_vec]; exact sub_pos.2 (h5 j).2
  · exact pnt_core (C := C) (g := G) s01 P hD h1 h2 h3 h4 h5 (k := .l (.inl i)) fun h => h
  · exact absurd rfl (hi c)

/-! ## 4. Cells -/
/-- a cell of the window as a cell of the base -/
theorem cell_at (P : Par d A W Δ B) (hD : Hts Δ D) (s01 : ∀ j i, 0 < d.s j i ∧ d.s j i < 1) (H : BH d A D n m a0 c0 f g E ok) {x z : ℝ} (hx : ∃ s, s < nb ∧ fw d A D s = x) (hz : ∃ c, c < 2 * A.hh + 1 ∧ gw A c = z)
    (x2 : x ^ 2 < (A.hh : ℝ) ^ 2) (z2 : z ^ 2 < (A.hh : ℝ) ^ 2) :
    ∃ t c, (gbase n m f g E ok).A t c = cellF x z ∧ ∀ S : Finset (Fin r), (∀ a, 0 ≤ pnt (x, x ^ 2) (z, z ^ 2) (ind S) (wL d A D G a)) → (gbase n m f g E ok).valid (wL d A D G) t c S := by
  obtain ⟨n3, m3⟩ := nb3 P
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨c, hc, rfl⟩ := hz
  have t2 := H.emb.t2; have r2 := H.emb.r2
  have : NeZero n := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  have e : (gbase n m f g E ok).A ((a0 + s : ℕ) : ZMod n) ((c0 + c : ℕ) : ZMod m) = cellF (fw d A D s) (gw A c) := by
    show PT4.Arith.TL (pt (f _)) (pt (g _)) = _
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega), H.emb.ef s hs, H.emb.eg c hc, A_cell]
  refine ⟨_, _, e, fun S hS i => ?_⟩
  rw [e, TL_ind]
  exact pos_of P hD s01 H ⟨pg_pt (fw_inc P hD) n3 hs, pg_pt gw_inc m3 hc, x2, z2, ind_box S⟩ hS i

/-- the rim cells are cells of the base -/
theorem rim_at (P : Par d A W Δ B) (hD : Hts Δ D) (s01 : ∀ j i, 0 < d.s j i ∧ d.s j i < 1) (H : BH d A D n m a0 c0 f g E ok) (j : J) (i : Fin (r + 2)) (k : Fin 6) :
    ∃ t c, (gbase n m f g E ok).A t c = cellF (rx d A D j i k) (rz d A j i k) ∧ ∀ S : Finset (Fin r), (∀ a, 0 ≤ pnt (rx d A D j i k, rx d A D j i k ^ 2) (rz d A j i k, rz d A j i k ^ 2) (ind S) (wL d A D G a)) →
      (gbase n m f g E ok).valid (wL d A D G) t c S := by
  obtain ⟨b1, b2, b3, b4⟩ := big P
  have W0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have Δ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have B0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have bu : |(d.u j : ℝ)| ≤ B := by exact_mod_cast P.bu j
  have bv : |(d.v j : ℝ)| ≤ B := by exact_mod_cast P.bv j
  have bu := abs_le.1 bu; have bv := abs_le.1 bv
  have hx : (d.u j : ℝ) < rx d A D j i k ∧ rx d A D j i k < d.u j + 1 / 2 := mcol_bd P (hD j).1 (hD j).2 (s01 j) i k
  obtain ⟨-, z1, z2, w, hw⟩ := rz_bd P j i k
  refine cell_at P hD s01 H ⟨(A.e.symm (.inr (j, i, k))).val, Fin.is_lt _, fw_e D _⟩ ?_ (sq_lt_of (by linarith) (by linarith)) (sq_lt_of z1 z2)
  rw [hw] at z1 z2 ⊢
  refine row_int (abs_le.2 ⟨?_, ?_⟩)
  · have : -(A.hh : ℤ) < w := by exact_mod_cast z1
    exact this.le
  · have : w < (A.hh : ℤ) := by exact_mod_cast z2
    exact this.le

/-- the cells of the linking caps are cells of the base -/
theorem lnk_at (P : Par d A W Δ B) (hD : Hts Δ D) (s01 : ∀ j i, 0 < d.s j i ∧ d.s j i < 1) (H : BH d A D n m a0 c0 f g E ok) (l : Fin r × Bool) (i : Fin 4) {R : ℕ} (hR : R ≤ 2) :
    ∃ t c, (gbase n m f g E ok).A t c = cellF (sq (A.M l) 0 R i).1 (sq (A.M l) 0 R i).2 ∧
      ∀ S : Finset (Fin r), (∀ a, 0 ≤ pnt ((sq (A.M l) 0 R i).1, (sq (A.M l) 0 R i).1 ^ 2) ((sq (A.M l) 0 R i).2, (sq (A.M l) 0 R i).2 ^ 2) (ind S) (wL d A D G a)) →
      (gbase n m f g E ok).valid (wL d A D G) t c S := by
  have hM := P.hM l; have hM2 := P.hh2 l; have hh1 := P.hh1
  have b4 : 100 ≤ A.ka := by exact_mod_cast (big P).2.2.2
  obtain ⟨x, z, hx, hz, x1, x2, z1, z2⟩ : ∃ x z : ℤ, (sq (A.M l) 0 R i).1 = x ∧ (sq (A.M l) 0 R i).2 = z ∧ -(A.hh : ℤ) < x ∧ x < A.hh ∧ -(A.hh : ℤ) < z ∧ z < A.hh := by
    fin_cases i
    · exact ⟨A.M l + R, 0, by simp [PT4.Dim.Lay.sq], by simp [PT4.Dim.Lay.sq], by omega, by omega, by omega, by omega⟩
    · exact ⟨A.M l - R, 0, by simp [PT4.Dim.Lay.sq], by simp [PT4.Dim.Lay.sq], by omega, by omega, by omega, by omega⟩
    · exact ⟨A.M l, R, by simp [PT4.Dim.Lay.sq], by simp [PT4.Dim.Lay.sq], by omega, by omega, by omega, by omega⟩
    · exact ⟨A.M l, -R, by simp [PT4.Dim.Lay.sq], by simp [PT4.Dim.Lay.sq], by omega, by omega, by omega, by omega⟩
  rw [hx, hz]
  exact cell_at P hD s01 H (col_int d A D (abs_le.2 ⟨x1.le, x2.le⟩)) (row_int (abs_le.2 ⟨z1.le, z2.le⟩)) (sq_lt_of (by exact_mod_cast x1) (by exact_mod_cast x2)) (sq_lt_of (by exact_mod_cast z1) (by exact_mod_cast z2))

end

end PT4.Fdm.W
