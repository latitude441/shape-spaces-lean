/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetGeneric.Conf
public import Library.FacetGeneric.Lattice
public import Library.FacetK.Red
public import Library.FacetLists.Weak

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE HOST WHOSE WINDOW COLUMNS MOVE WITH THE CLASS. `Win`: a window = columns fb y (they depend on the class y), rows gb, caps D y (locked by cells of the window), further vectors W y (locked by cells and by pins), pins (P y j, Q y j) (points over one column, locked by caps D and sides). `Host`: a core with named moving columns (`WCore`), whose columns number t0, .., t0+nb-1 are the window columns and whose caps are > 0 in the window. `Host.conf`: the sides, the caps of the core, the caps D, the vectors W and the pins are a configuration of statement L1.
The caps C, D together are a weak system `SysJ` (caps may overlap; each cap is known from its VALID zero cells): a rim cell of C is outside of the window, where D > 0; the rim cells of D are in the window, where C > 0. So the valid cells of a realization give one class y' and a linear isomorphism (`rig_c`): the caps of the core alone fix all columns, the moving ones included. The lattice is one by `win_lattice`. A pin is in the polygon of the window columns; the sides that are 0 at it are sides of the window. W is known from cells and pins by `kw`.

Notes on the statements. The other fields are finitely many signs and independence statements in the window. No cited theorem, no table.

=== STATEMENTS
* Win, Host, sysJ, rigJ, lat, conf : A window (`Win`) is a set of columns, which may change with the parameter y, a set of rows, caps that are known from cells of the window, further vectors W that are known from cells and from points over a column (pins), with tables that do not depend on y. A host (`Host`) is a core whose named columns are the columns of the window and whose caps are positive in the window. The sides, the caps of the core, the caps of the window, the vectors W and the pins are a configuration (`Host.conf`).
* core_prop : Two caps of a core are not proportional
* cap0_pos : The host caps are > 0 at a cell with column < N1 and row < M1
* dout : D >= 0 where a cap of the core is not > 0
* rimJ : a rim cell of a cap of the core is valid for all caps
* sameJ : All signs of the caps are the same for two classes
* wval : The value of W at a valid cell
-/

/-! # Facet generic: host

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module PT4.Arith PT4.Per

open PT4.Cls (VV EE gv gvec okc Incc Same EE_cap Inc1 Grid T_A T_B T_C PG sv col_core okc_same incc_same)

open PT4.Face.J (SysJ)

open PT4.Fk (Bd)

open PT4.Fp (WCore)

namespace PT4.Fb

open PT4.Fv (E5)

/-- the vector of a side of the window polygon of the columns -/
noncomputable def sdv (nb : ℕ) (fb : ℕ → ℝ) (t : ℕ) : Fin 5 → ℝ := ![side nb fb t 0, side nb fb t 1, side nb fb t 2, 0, 0]

/-- A FAMILY OF WINDOWS -/
structure Win {S β O J : Type} (nb mb : ℕ) (fb : S → ℕ → ℝ) (gb : ℕ → ℝ) (D : S → β → Ell) (W : S → O → Ell) (P Q : S → J → ℝ × ℝ) (zD : J → β → Prop) (zO : J → O → Prop) (zA : J → ℕ → Prop) : Prop where
  hn : 3 ≤ nb
  hm : 3 ≤ mb
  hf : ∀ s, Inc1 nb (fb s)
  hg : Inc1 mb gb
  posD : ∀ s b, 0 < (D s b).la ∧ 0 < (D s b).mu
  posW : ∀ s o, 0 < (W s o).la ∧ 0 < (W s o).mu
  /-- all caps are > 0 at the border of the window -/
  bA : ∀ s k r, r < mb → 0 < (Sum.elim (D s) (W s) k).F (fb s 0) (gb r) ∧ 0 < (Sum.elim (D s) (W s) k).F (fb s (nb - 1)) (gb r)
  bB : ∀ s k t, t < nb → 0 < (Sum.elim (D s) (W s) k).F (fb s t) (gb 0) ∧ 0 < (Sum.elim (D s) (W s) k).F (fb s t) (gb (mb - 1))
  hole : ∀ s k, ∃ t r, t < nb ∧ r < mb ∧ (Sum.elim (D s) (W s) k).F (fb s t) (gb r) < 0
  far : ∀ s b, ∀ x z : ℝ, fb s (nb - 1) ≤ x ∨ gb (mb - 1) ≤ z → 0 < (D s b).F x z
  /-- the signs of D at the window cells do not depend on the class; W is >= 0 at the valid cells, with constant zeros -/
  same : ∀ s s' b t r, t < nb → r < mb → ((D s b).F (fb s t) (gb r) < 0 ↔ (D s' b).F (fb s' t) (gb r) < 0) ∧ ((D s b).F (fb s t) (gb r) = 0 ↔ (D s' b).F (fb s' t) (gb r) = 0)
  wnn : ∀ s o t r, t < nb → r < mb → (∀ b, 0 ≤ (D s b).F (fb s t) (gb r)) → 0 ≤ (W s o).F (fb s t) (gb r)
  wz : ∀ s s' o t r, t < nb → r < mb → (∀ b, 0 ≤ (D s b).F (fb s t) (gb r)) → (W s o).F (fb s t) (gb r) = 0 → (W s' o).F (fb s' t) (gb r) = 0
  prop : ∀ s b b', ∀ k : ℝ, (D s b').vec = k • (D s b).vec → b = b'
  /-- each D is known from its valid zero cells -/
  lockD : ∀ s b, ∀ e : E5, (∀ t r, t < nb → r < mb → (D s b).F (fb s t) (gb r) = 0 → (∀ b', 0 ≤ (D s b').F (fb s t) (gb r)) → T (pt (fb s t)) (pt (gb r)) e = 0) → ∃ k : ℝ, e = k • (D s b).vec
  /-- the pins -/
  pA : ∀ s j, PG nb (fb s) (P s j) ∧ 0 < sv nb (fb s) (nb - 1) (P s j)
  pB : ∀ s j r, r < mb → 0 < sv mb gb r (Q s j)
  pz : ∀ s j t, t + 1 < nb → (sv nb (fb s) t (P s j) = 0 ↔ zA j t)
  dj : ∀ s j b, 0 ≤ T (P s j) (Q s j) (D s b).vec ∧ (T (P s j) (Q s j) (D s b).vec = 0 ↔ zD j b)
  wj : ∀ s j o, 0 ≤ T (P s j) (Q s j) (W s o).vec ∧ (T (P s j) (Q s j) (W s o).vec = 0 ↔ zO j o)
  ky : ∀ s j, ∀ L : Dual ℝ E5, (∀ t, t + 1 < nb → zA j t → L (sdv nb (fb s) t) = 0) → (∀ b, zD j b → L (D s b).vec = 0) → ∃ l : ℝ, L = l • TL (P s j) (Q s j)
  /-- each W is known from the valid cells and the pins where it is 0 -/
  kw : ∀ s o, ∀ e : E5, (∀ t r, t < nb → r < mb → (∀ b, 0 ≤ (D s b).F (fb s t) (gb r)) → (W s o).F (fb s t) (gb r) = 0 → T (pt (fb s t)) (pt (gb r)) e = 0) →
    (∀ j, zO j o → T (P s j) (Q s j) e = 0) → ∃ l : ℝ, e = l • (W s o).vec
  inj : ∀ s o o', ∀ l : ℝ, (W s o').vec = l • (W s o).vec → o' = o
  new : ∀ s o b, ∀ l : ℝ, (W s o).vec ≠ l • (D s b).vec
  /-- CONDITION (6): the windows have the same faces, by names -/
  lat : ∀ s s', ∀ φ : Dual ℝ E5, (∀ v, 0 ≤ φ (gvec nb mb (fb s) gb (Sum.elim (D s) (W s)) v)) → ∃ φ' : Dual ℝ E5, (∀ v, 0 ≤ φ' (gvec nb mb (fb s') gb (Sum.elim (D s') (W s')) v)) ∧
    ∀ v, φ' (gvec nb mb (fb s') gb (Sum.elim (D s') (W s')) v) = 0 ↔ φ (gvec nb mb (fb s) gb (Sum.elim (D s) (W s)) v) = 0

structure Host {Λ Y ι β O J : Type} [Fintype Λ] (N1 M1 : ℕ) (pl : Λ → ℕ) (ξ : Y → Λ → ℝ) (C : Y → ι → Ell) (nb mb t0 r0 : ℕ) (fb : Y → ℕ → ℝ) (D : Y → β → Ell) (W : Y → O → Ell) (P Q : Y → J → ℝ × ℝ)
    (zD : J → β → Prop) (zO : J → O → Prop) (zA : J → ℕ → Prop) : Prop where
  K : WCore N1 M1 pl ξ C
  W : Win nb mb fb (fun r => ((r0 + r : ℕ) : ℝ)) D W P Q zD zO zA
  t1 : 0 < t0
  t2 : t0 + nb < N1 + Fintype.card Λ + 100 + 1
  r1 : 0 < r0
  r2 : r0 + mb ≤ M1
  ef : ∀ y t, t < nb → col N1 (XF (ξ y)) (t0 + t) = fb y t
  top : ∀ y, fb y (nb - 1) ≤ N1 - 1
  free : ∀ y i t r, t < nb → r < mb → 0 < (C y i).F (fb y t) ((r0 + r : ℕ) : ℝ)

section

variable {Λ Y ι β O J : Type} [Fintype Λ] {N1 M1 : ℕ} {pl : Λ → ℕ} {ξ : Y → Λ → ℝ} {C : Y → ι → Ell} {nb mb t0 r0 : ℕ} {fb : Y → ℕ → ℝ} {D : Y → β → Ell} {W : Y → O → Ell} {P Q : Y → J → ℝ × ℝ}
  {zD : J → β → Prop} {zO : J → O → Prop} {zA : J → ℕ → Prop}

theorem T_smul (p q : ℝ × ℝ) (k : ℝ) (e : E5) : T p q (k • e) = k * T p q e := by simp only [T, Pi.smul_apply, smul_eq_mul]; ring

omit [Fintype Λ] in
/-- two caps of a core are not proportional -/
theorem core_prop {X : Finset ℝ} {C : ι → Ell} (S : PT4.Cls.Sys0 N1 M1 X C) (i j : ι) (k : ℝ) (e : (C j).vec = k • (C i).vec) : i = j := by
  by_contra ne
  obtain ⟨x, hx, z, hz, neg⟩ := S.I2hole i
  have q := S.I2 i j ne x hx z hz neg
  rw [← T_vec, e, T_smul, T_vec] at q
  have e2 : (C j).la = k * (C i).la := by simpa [Ell.vec] using congrFun e 2
  have k0 : 0 < k := pos_of_mul_pos_left (by rw [← e2]; exact (S.ell j).1) (S.ell i).1.le
  linarith [mul_neg_of_pos_of_neg k0 neg]

/-- the host caps are > 0 at a cell with column < N1 and row < M1 -/
theorem cap0_pos {X : Finset ℝ} (hg : PT4.Arith.Good N1 X) {t r : ℕ} (ht : t < nn N1 X) (h1 : col N1 X t < N1) (h2 : r < M1) (d : {c : Ix0 // c.Ok N1 M1 X.card}) : 0 < (cap0 N1 M1 X d.1).F (col N1 X t) r := by
  by_contra k
  have a3 := (lt_iff_xi (col N1 X t) N1).1 (by push_cast; exact h1)
  rcases non_out (cell hg ht) ((c0_signs hg d.2 ht r).2 (not_lt.1 k)) with q | q <;> omega

theorem Host.freeE (H : Host N1 M1 pl ξ C nb mb t0 r0 fb D W P Q zD zO zA) (y : Y) (κ) (t r : ℕ) (ht : t < nb) (hr : r < mb) :
    0 < (EE N1 M1 (Fintype.card Λ) (XF (ξ y)) (C y) κ).F (fb y t) ((r0 + r : ℕ) : ℝ) := by
  have hc := H.K.nm.card y
  have hg := H.K.nm.good y
  have t2 := H.t2; have r2 := H.r2
  have e := H.ef y t ht
  have top := H.top y
  have le : fb y t ≤ fb y (nb - 1) := by
    rcases (by omega : t ≤ nb - 1).lt_or_eq with q | q
    · exact (H.W.hf y _ _ q (by omega)).le
    · rw [q]
  have fr := fun i => H.free y i t r ht hr
  rcases κ with i | d
  · exact fr i
  · revert d t2
    rw [← hc]
    intro t2 d
    rw [← e]
    exact cap0_pos hg (by simp only [nn]; omega) (by rw [e]; linarith) (by omega) d

theorem Host.emb (H : Host N1 M1 pl ξ C nb mb t0 r0 fb D W P Q zD zO zA) (y : Y) :
    Emb (N1 + Fintype.card Λ + 100 + 1) (mm M1) nb mb t0 r0 (col N1 (XF (ξ y))) (fun k => (k : ℝ)) (fb y) (fun r => ((r0 + r : ℕ) : ℝ)) (EE N1 M1 (Fintype.card Λ) (XF (ξ y)) (C y)) (Sum.elim (D y) (W y)) where
  G := H.K.grid y
  t1 := H.t1
  t2 := H.t2
  r1 := H.r1
  r2 := by have := H.r2; simp only [mm]; omega
  ef := H.ef y
  eg := fun r _ => rfl
  bd := fun k => ⟨H.W.hn, H.W.hm, H.W.hf y, H.W.hg, by rcases k with b | o; exacts [(H.W.posD y b).1, (H.W.posW y o).1], by rcases k with b | o; exacts [(H.W.posD y b).2, (H.W.posW y o).2],
    fun t ht => ⟨(H.W.bB y k t ht).1.le, (H.W.bB y k t ht).2.le⟩, fun r hr => ⟨(H.W.bA y k r hr).1.le, (H.W.bA y k r hr).2.le⟩, H.W.hole y k⟩
  bA := H.W.bA y
  bB := H.W.bB y
  free := H.freeE y

/-- D >= 0 where a cap of the core is not > 0 -/
theorem Host.dout (H : Host N1 M1 pl ξ C nb mb t0 r0 fb D W P Q zD zO zA) (y : Y) (k : β ⊕ O) (κ) {t r : ℕ} (ht : t < N1 + Fintype.card Λ + 100 + 1) (hr : r < mm M1)
    (h : (EE N1 M1 (Fintype.card Λ) (XF (ξ y)) (C y) κ).F (col N1 (XF (ξ y)) t) r ≤ 0) : 0 < (Sum.elim (D y) (W y) k).F (col N1 (XF (ξ y)) t) r := by
  refine (H.emb y).out k ht hr fun ⟨b1, b2, b3, b4⟩ => absurd h (not_le.2 ?_)
  have := H.freeE y κ (t - t0) (r - r0) (by omega) (by omega)
  rwa [← H.ef y _ (by omega), show t0 + (t - t0) = t by omega, show r0 + (r - r0) = r by omega] at this

theorem Host.sysJ (H : Host N1 M1 pl ξ C nb mb t0 r0 fb D W P Q zD zO zA) (y : Y) : SysJ N1 M1 (XF (ξ y)) (Sum.elim (C y) (D y)) := by
  have S := H.K.sys y
  have hg := H.K.nm.good y
  have n := H.K.nm.nn_eq y
  have t2 := H.t2; have r2 := H.r2; have hn := H.W.hn; have hm := H.W.hm
  have top := H.top y
  have hM : ((r0 + (mb - 1) : ℕ) : ℝ) ≤ M1 := by exact_mod_cast (by omega : r0 + (mb - 1) ≤ M1)
  have le : ∀ t < nb, fb y t ≤ fb y (nb - 1) := fun t ht => by
    rcases (by omega : t ≤ nb - 1).lt_or_eq with q | q
    · exact (H.W.hf y _ _ q (by omega)).le
    · rw [q]
  have mix : ∀ i b, ∀ k : ℝ, (C y i).vec = k • (D y b).vec → False := fun i b k e => by
    obtain ⟨t, r, ht, hr, neg⟩ := H.W.hole y (.inl b)
    have neg : (D y b).F (fb y t) ((r0 + r : ℕ) : ℝ) < 0 := neg
    have q := H.free y i t r ht hr
    rw [← T_vec, e] at q
    have e2 : (C y i).la = k * (D y b).la := by simpa [Ell.vec] using congrFun e 2
    have k0 : 0 < k := pos_of_mul_pos_left (by rw [← e2]; exact (S.ell i).1) (H.W.posD y b).1.le
    have e3 : T (pt (fb y t)) (pt ((r0 + r : ℕ) : ℝ)) (k • (D y b).vec) = k * (D y b).F (fb y t) ((r0 + r : ℕ) : ℝ) := by
      rw [← T_vec]; simp only [T, Pi.smul_apply, smul_eq_mul]; ring
    rw [e3] at q
    linarith [mul_neg_of_pos_of_neg k0 neg]
  refine ⟨S.hX, ?_, ?_, ?_, ?_⟩
  · rintro (i | b)
    · exact ⟨(S.ell i).1, (S.ell i).2.1⟩
    · exact H.W.posD y b
  · rintro (i | b) x z hx
    · exact S.I1 i x z hx
    · exact H.W.far y b x z (hx.imp (fun k => by linarith) fun k => hM.trans k)
  · rintro (i | b) (j | b') k e
    · -- two caps of the core: they are known from the layout
      exact congrArg _ (core_prop S i j k e)
    · refine (mix i b' k⁻¹ ?_).elim
      have k0 : k ≠ 0 := by
        rintro rfl
        have := congrFun e 2
        simp [Ell.vec] at this
        exact (H.W.posD y b').1.ne' this
      have e : (D y b').vec = k • (C y i).vec := e
      rw [e, smul_smul, inv_mul_cancel₀ k0, one_smul]
    · exact (mix j b k e).elim
    · exact congrArg _ (H.W.prop y b b' k e)
  · rintro (i | b) e he
    · refine S.I3 i e fun x hx z hz h0 => he x hx z hz h0 ?_
      have hx' : x ∈ Cols (N1 + 100) (XF (ξ y)) := hx.imp id fun ⟨k, h1, h2⟩ => ⟨k, by omega, h2⟩
      obtain ⟨t, ht, rfl⟩ := col_surj hg hx'
      rw [n] at ht
      rintro (j | b)
      · by_contra k
        rcases eq_or_ne j i with rfl | ne
        · exact k (le_of_eq h0.symm)
        · exact (S.I2 j i ne _ hx z hz (not_le.1 k)).ne' h0
      · exact (H.dout y (.inl b) (.inl i) ht (by simp only [mm]; omega) (le_of_eq h0)).le
    · obtain ⟨k, hk⟩ := H.W.lockD y b e fun t r ht hr h0 hv => by
        have cm : fb y t ∈ Cols N1 (XF (ξ y)) := by
          have := col_mem hg (t := t0 + t) (by rw [n]; omega)
          rw [H.ef y t ht] at this
          rcases this with q | ⟨k, h1, h2⟩
          · exact Or.inl q
          · refine Or.inr ⟨k, ?_, h2⟩
            have := le t ht
            rw [h2] at this
            have : (k : ℝ) < N1 := by linarith
            exact (by exact_mod_cast this : k < N1).le
        have := he _ cm (r0 + r) (by omega) h0 (by
          rintro (j | b')
          · exact (H.free y j t r ht hr).le
          · exact hv b')
        simp only [T, pt]
        linarith
      refine ⟨k, fun x z => ?_⟩
      have : T (pt x) (pt z) e = k * (D y b).F x z := by
        rw [hk, ← T_vec]; simp only [T, Pi.smul_apply, smul_eq_mul]; ring
      show _ = k * (D y b).F x z
      rw [← this]; simp only [T, pt]; ring

/-- a rim cell of a cap of the core is valid for all caps -/
theorem Host.rimJ (H : Host N1 M1 pl ξ C nb mb t0 r0 fb D W P Q zD zO zA) (y : Y) (i : ι) (t : ZMod (N1 + Fintype.card Λ + 100 + 1)) (r : ZMod (mm M1)) (e : (C y i).F (col N1 (XF (ξ y)) t.val) (r.val : ℝ) = 0) :
    okc N1 M1 (Fintype.card Λ) (XF (ξ y)) (Sum.elim (C y) (D y)) t r := by
  have := PT4.Cls.rim_okc (H.K.sys y) (H.K.nm.card y) i t r e
  rintro ((j | b) | d)
  · exact this (.inl j)
  · exact (H.dout y (.inl b) (.inl i) (ZMod.val_lt t) (ZMod.val_lt r) (le_of_eq e)).le
  · exact this (.inr d)

theorem Host.rowJ (H : Host N1 M1 pl ξ C nb mb t0 r0 fb D W P Q zD zO zA) (y : Y) (r : ZMod (mm M1)) (a b : ZMod (N1 + Fintype.card Λ + 100 + 1)) :
    ∃ t, okc N1 M1 (Fintype.card Λ) (XF (ξ y)) (Sum.elim (C y) (D y)) t r ∧ t ≠ a ∧ t ≠ b := by
  have hc := H.K.nm.card y
  have hA := H.sysJ y
  revert a b
  rw [← hc]
  intro a b
  obtain ⟨t, o, h1, h2⟩ := PT4.Face.J.row_free hA r a b
  exact ⟨t, (PT4.Cls.okc_iff t r).2 o, h1, h2⟩

/-- the valid cells and all caps force the columns to be those of one class -/
theorem Host.rigJ (H : Host N1 M1 pl ξ C nb mb t0 r0 fb D W P Q zD zO zA) : ∀ (y : Y) (a : ZMod (N1 + Fintype.card Λ + 100 + 1) → ℝ × ℝ), PT4.Red.Poly a → (∀ t, ∀ k : ℕ, col N1 (XF (ξ y)) t.val = k → a t = PT4.Arith.pt (k : ℝ)) →
    (∀ i : ι ⊕ β, ∃ f g : Fin 3 → ℝ, ∀ t r, okc N1 M1 (Fintype.card Λ) (XF (ξ y)) (Sum.elim (C y) (D y)) t r → 0 ≤ PT4.Arith.aff f (a t) + PT4.Arith.aff g (PT4.Arith.pt (r.val : ℝ)) ∧
      (PT4.Arith.aff f (a t) + PT4.Arith.aff g (PT4.Arith.pt (r.val : ℝ)) = 0 ↔ ((Sum.elim (C y) (D y) : ι ⊕ β → Ell) i).F (col N1 (XF (ξ y)) t.val) (r.val : ℝ) = 0)) →
    ∃ y', ∀ t, a t = PT4.Arith.pt (col N1 (XF (ξ y')) t.val) := by
  intro y a pa ha hc
  have h := H.K
  have hX := h.nm.card y
  have S0 := h.sys y
  have hg := h.nm.good y
  have n := h.nm.nn_eq y
  have val : ∀ t : ℕ, t < N1 + Fintype.card Λ + 100 + 1 → ((t : ℕ) : ZMod (N1 + Fintype.card Λ + 100 + 1)).val = t := fun t ht => ZMod.val_cast_of_lt ht
  have rval : ∀ z : ℕ, z < mm M1 → ((z : ℕ) : ZMod (mm M1)).val = z := fun z hz => ZMod.val_cast_of_lt hz
  have idx : ∀ τ : ℕ ⊕ Λ, ∃ t : ZMod (N1 + Fintype.card Λ + 100 + 1), In N1 τ → col N1 (XF (ξ y)) t.val = cv (ξ y) τ := by
    intro τ
    by_cases q : In N1 τ
    · obtain ⟨t, h1, h2⟩ := h.nm.col_of y q
      exact ⟨(t : ZMod _), fun _ => by rw [val t h1]; exact h2⟩
    · exact ⟨0, fun k => absurd k q⟩
  choose J hJ using idx
  have Ju : ∀ (t : ZMod (N1 + Fintype.card Λ + 100 + 1)) (τ : ℕ ⊕ Λ), In N1 τ → col N1 (XF (ξ y)) t.val = cv (ξ y) τ → t = J τ := by
    intro t τ h1 h2
    apply ZMod.val_injective
    exact col_inj hg (by rw [n]; exact ZMod.val_lt t) (by rw [n]; exact ZMod.val_lt _) (by rw [h2, hJ τ h1])
  have Jl : ∀ s t, In N1 s → In N1 t → (cv (ξ y) s < cv (ξ y) t ↔ (J s).val < (J t).val) := by
    intro s t h1 h2
    rw [← hJ s h1, ← hJ t h2]
    exact col_lt_iff hg (by rw [n]; exact ZMod.val_lt _) (by rw [n]; exact ZMod.val_lt _)
  have rimc : ∀ i τ, ∀ z : ℕ, (C y i).F (cv (ξ y) τ) z = 0 → In N1 τ ∧ z < M1 := by
    intro i τ z e
    constructor
    · rcases τ with m | b
      · show m ≤ N1 + 100
        by_contra k
        have := S0.I1 i (m : ℝ) z (Or.inl (by exact_mod_cast (by omega : N1 ≤ m)))
        rw [show cv (ξ y) (.inl m) = (m : ℝ) from rfl] at e
        rw [e] at this; exact lt_irrefl _ this
      · trivial
    · by_contra k
      have := S0.I1 i (cv (ξ y) τ) z (Or.inr (by exact_mod_cast (not_lt.1 k)))
      rw [e] at this; exact lt_irrefl _ this
  suffices Q : ∃ y', ∀ b, (Sum.elim (fun m : ℕ => if m ≤ N1 + 100 then a (J (.inl m)) else pt (m : ℝ)) (fun b => a (J (.inr b))) : ℕ ⊕ Λ → ℝ × ℝ) (.inr b) = pt (ξ y' b) by
    obtain ⟨y', hy'⟩ := Q
    refine ⟨y', fun t => ?_⟩
    obtain ⟨τ, i, e1, e2⟩ := h.nm.col_tau y y' (ZMod.val_lt t)
    rw [e2, Ju t τ i e1]
    rcases τ with m | b
    · exact ha _ m (hJ _ i)
    · exact hy' b
  refine h.rigid y _ ?_ ?_ ?_
  · intro m hm
    show (if m ≤ N1 + 100 then a (J (.inl m)) else pt (m : ℝ)) = _
    rw [ite_eq_left hm]
    exact ha _ m (hJ _ hm)
  · -- the order
    have eB : ∀ τ, In N1 τ → (Sum.elim (fun m : ℕ => if m ≤ N1 + 100 then a (J (.inl m)) else pt (m : ℝ)) (fun b => a (J (.inr b))) τ) = a (J τ) := by
      intro τ i
      rcases τ with m | b
      · show (if m ≤ N1 + 100 then a (J (.inl m)) else pt (m : ℝ)) = _
        exact ite_eq_left i
      · rfl
    rintro s t ⟨h1, h2, h3, h4⟩
    have q := (Jl s t h1 h2).1 h3
    have b3 := ZMod.val_lt (J t)
    have vs : (J s + 1).val = (J s).val + 1 := by rw [puValSucc (by omega), ite_eq_left (by omega)]
    have succ : J t = J s + 1 := by
      apply ZMod.val_injective
      rw [vs]
      by_contra k
      obtain ⟨σ, i, e⟩ := h.nm.col_name y (ZMod.val_lt (J s + 1))
      have e3 := Ju _ σ i e
      refine h4 σ i ⟨(Jl s σ h1 i).2 ?_, (Jl σ t i h2).2 ?_⟩
      · rw [← e3, vs]; omega
      · rw [← e3, vs]; omega
    obtain ⟨u, v, w, hh⟩ := pa (J s)
    refine ⟨u, v, w, ?_, ?_, ?_⟩
    · simp only [eB s h1]; exact (hh _).2.2 (Or.inl rfl)
    · simp only [eB t h2]; exact (hh _).2.2 (Or.inr succ)
    · intro r i n1 n2
      simp only [eB r i]
      refine lt_of_le_of_ne (hh _).1 (fun q => ?_)
      have Jinj : ∀ s', In N1 s' → J r = J s' → r = s' := fun s' h1 e => h.nm.cv_inj y (by rw [← hJ r i, ← hJ s' h1, e])
      rcases (hh _).2.1 q.symm with q | q
      · exact n1 (Jinj s h1 q)
      · exact n2 (Jinj t h2 (q.trans succ.symm))
  · -- the caps
    intro i
    obtain ⟨f, g, hfg⟩ := hc (.inl i)
    refine ⟨f, g, ?_, ?_⟩
    · intro τ z e
      obtain ⟨i1, i2⟩ := rimc i τ z e
      have zz : z < mm M1 := by simp only [mm]; omega
      have F0 : (C y i).F (col N1 (XF (ξ y)) (J τ).val) (((z : ℕ) : ZMod (mm M1)).val : ℝ) = 0 := by rw [rval z zz, hJ τ i1]; exact e
      have q := (hfg (J τ) (z : ZMod (mm M1)) (H.rimJ y i _ _ F0)).2.2 F0
      rw [rval z zz] at q
      rcases τ with m | b
      · show PT4.Arith.aff f (if m ≤ N1 + 100 then a (J (.inl m)) else pt (m : ℝ)) + _ = 0
        rw [ite_eq_left (show m ≤ N1 + 100 from i1)]; exact q
      · exact q
    · intro z hz
      have zz : z < mm M1 := by simp only [mm]; omega
      by_cases k : ∃ t, okc N1 M1 (Fintype.card Λ) (XF (ξ y)) (Sum.elim (C y) (D y)) t (z : ZMod (mm M1)) ∧ (C y i).F (col N1 (XF (ξ y)) t.val) (z : ℝ) ≠ 0
      · obtain ⟨t, o, ne⟩ := k
        refine ⟨a t, fun e => ne ?_⟩
        have := (hfg t _ o).2.1 (by rw [rval z zz]; exact e)
        rwa [rval z zz] at this
      · exfalso
        -- the last column N1 + 100 is not on the rim, and a valid cell of the row off two columns exists
        have key : ∀ t : ZMod (N1 + Fintype.card Λ + 100 + 1), okc N1 M1 (Fintype.card Λ) (XF (ξ y)) (Sum.elim (C y) (D y)) t (z : ZMod (mm M1)) → (C y i).F (col N1 (XF (ξ y)) t.val) (z : ℝ) = 0 := fun t o => by_contra fun q => k ⟨t, o, q⟩
        obtain ⟨t1, o1, -, -⟩ := H.rowJ y (z : ZMod (mm M1)) 0 0
        obtain ⟨t2, o2, n2, -⟩ := H.rowJ y (z : ZMod (mm M1)) t1 t1
        obtain ⟨t3, o3, n3, n4⟩ := H.rowJ y (z : ZMod (mm M1)) t1 t2
        have e1 := key t1 o1; have e2 := key t2 o2; have e3 := key t3 o3
        have cne : ∀ t t' : ZMod (N1 + Fintype.card Λ + 100 + 1), t ≠ t' → col N1 (XF (ξ y)) t.val - col N1 (XF (ξ y)) t'.val ≠ 0 := by
          intro t t' q e
          exact q (ZMod.val_injective _ (col_inj hg (by rw [n]; exact ZMod.val_lt t) (by rw [n]; exact ZMod.val_lt t') (sub_eq_zero.1 e)))
        have la := (S0.ell i).1
        simp only [Ell.F] at e1 e2 e3
        have a12 := cne _ _ n2; have a13 := cne _ _ n3; have a23 := cne _ _ n4
        have s1 : (col N1 (XF (ξ y)) t2.val - col N1 (XF (ξ y)) t1.val) * (col N1 (XF (ξ y)) t2.val + col N1 (XF (ξ y)) t1.val - 2 * (C y i).c) = 0 := by
          have : (C y i).la * ((col N1 (XF (ξ y)) t2.val - col N1 (XF (ξ y)) t1.val) * (col N1 (XF (ξ y)) t2.val + col N1 (XF (ξ y)) t1.val - 2 * (C y i).c)) = 0 := by linear_combination e2 - e1
          exact (mul_eq_zero.1 this).resolve_left la.ne'
        have s2 : (col N1 (XF (ξ y)) t3.val - col N1 (XF (ξ y)) t1.val) * (col N1 (XF (ξ y)) t3.val + col N1 (XF (ξ y)) t1.val - 2 * (C y i).c) = 0 := by
          have : (C y i).la * ((col N1 (XF (ξ y)) t3.val - col N1 (XF (ξ y)) t1.val) * (col N1 (XF (ξ y)) t3.val + col N1 (XF (ξ y)) t1.val - 2 * (C y i).c)) = 0 := by linear_combination e3 - e1
          exact (mul_eq_zero.1 this).resolve_left la.ne'
        have s1' := (mul_eq_zero.1 s1).resolve_left a12
        have s2' := (mul_eq_zero.1 s2).resolve_left a13
        exact a23 (by linarith)

/-- all signs of the caps are the same for two classes -/
theorem Host.sameJ (H : Host N1 M1 pl ξ C nb mb t0 r0 fb D W P Q zD zO zA) (y y' : Y) : Same (N1 + Fintype.card Λ + 100 + 1) (mm M1) (col N1 (XF (ξ y))) (fun k => (k : ℝ)) (col N1 (XF (ξ y'))) (fun k => (k : ℝ))
    (EE N1 M1 (Fintype.card Λ) (XF (ξ y)) (Sum.elim (C y) (D y))) (EE N1 M1 (Fintype.card Λ) (XF (ξ y')) (Sum.elim (C y') (D y'))) := by
  have S := H.K.same' y y'
  rintro ((i | b) | d) t r ht hr
  · exact S (.inl i) t r ht hr
  · show ((D y b).F _ _ < 0 ↔ (D y' b).F _ _ < 0) ∧ ((D y b).F _ _ = 0 ↔ (D y' b).F _ _ = 0)
    by_cases k : t0 ≤ t ∧ t < t0 + nb ∧ r0 ≤ r ∧ r < r0 + mb
    · have := H.W.same y y' b (t - t0) (r - r0) (by omega) (by omega)
      rwa [← H.ef y _ (by omega), ← H.ef y' _ (by omega), show t0 + (t - t0) = t by omega, show r0 + (r - r0) = r by omega] at this
    · have a : 0 < (D y b).F _ _ := (H.emb y).out (.inl b) ht hr k
      have a' : 0 < (D y' b).F _ _ := (H.emb y').out (.inl b) ht hr k
      exact ⟨⟨fun q => absurd q (not_lt.2 a.le), fun q => absurd q (not_lt.2 a'.le)⟩, ⟨fun q => absurd q a.ne', fun q => absurd q a'.ne'⟩⟩
  · exact S (.inr d) t r ht hr

/-- the value of W at a valid cell -/
theorem Host.wval (H : Host N1 M1 pl ξ C nb mb t0 r0 fb D W P Q zD zO zA) (y : Y) (o : O) {t : ZMod (N1 + Fintype.card Λ + 100 + 1)} {r : ZMod (mm M1)} (h : okc N1 M1 (Fintype.card Λ) (XF (ξ y)) (Sum.elim (C y) (D y)) t r) :
    0 ≤ (W y o).F (col N1 (XF (ξ y)) t.val) (r.val : ℝ) ∧ ∀ y', (W y o).F (col N1 (XF (ξ y)) t.val) (r.val : ℝ) = 0 → (W y' o).F (col N1 (XF (ξ y')) t.val) (r.val : ℝ) = 0 := by
  by_cases k : t0 ≤ t.val ∧ t.val < t0 + nb ∧ r0 ≤ r.val ∧ r.val < r0 + mb
  · have hv : ∀ b, 0 ≤ (D y b).F (fb y (t.val - t0)) ((r0 + (r.val - r0) : ℕ) : ℝ) := fun b => by
      have : 0 ≤ (D y b).F (col N1 (XF (ξ y)) t.val) (r.val : ℝ) := h (.inl (.inr b))
      rwa [← H.ef y _ (by omega), show t0 + (t.val - t0) = t.val by omega, show r0 + (r.val - r0) = r.val by omega]
    have a := H.W.wnn y o (t.val - t0) (r.val - r0) (by omega) (by omega) hv
    have b := fun y' => H.W.wz y y' o (t.val - t0) (r.val - r0) (by omega) (by omega) hv
    simp only [← H.ef _ _ (by omega : t.val - t0 < nb), show t0 + (t.val - t0) = t.val by omega, show r0 + (r.val - r0) = r.val by omega] at a b
    exact ⟨a, b⟩
  · have a : 0 < (W y o).F _ _ := (H.emb y).out (.inr o) (ZMod.val_lt t) (ZMod.val_lt r) k
    exact ⟨a.le, fun y' q => absurd q a.ne'⟩

/-- the common names of the vectors: sides, then all caps of the core, then the window -/
def nmb (N1 M1 c : ℕ) (ι β O : Type) : VV (ι ⊕ β) N1 M1 c ⊕ O → ZMod (N1 + c + 100 + 1) ⊕ ZMod (mm M1) ⊕ ((ι ⊕ {d : Ix0 // d.Ok N1 M1 c}) ⊕ (β ⊕ O))
  | .inl (.inl t) => .inl t
  | .inl (.inr (.inl r)) => .inr (.inl r)
  | .inl (.inr (.inr (.inl (.inl i)))) => .inr (.inr (.inl (.inl i)))
  | .inl (.inr (.inr (.inl (.inr b)))) => .inr (.inr (.inr (.inl b)))
  | .inl (.inr (.inr (.inr d))) => .inr (.inr (.inl (.inr d)))
  | .inr o => .inr (.inr (.inr (.inr o)))

omit [Fintype Λ] in
theorem nmb_surj {c : ℕ} (v) : ∃ u, nmb N1 M1 c ι β O u = v := by
  rcases v with t | r | (i | d) | (b | o)
  exacts [⟨.inl (.inl t), rfl⟩, ⟨.inl (.inr (.inl r)), rfl⟩, ⟨.inl (.inr (.inr (.inl (.inl i)))), rfl⟩, ⟨.inl (.inr (.inr (.inr d))), rfl⟩, ⟨.inl (.inr (.inr (.inl (.inr b)))), rfl⟩, ⟨.inr o, rfl⟩]

omit [Fintype Λ] in
theorem nmb_vec {c : ℕ} {X : Finset ℝ} {C : ι → Ell} {D : β → Ell} {W : O → Ell} (u : VV (ι ⊕ β) N1 M1 c ⊕ O) :
    gvec (N1 + c + 100 + 1) (mm M1) (col N1 X) (fun k => (k : ℝ)) (Sum.elim (EE N1 M1 c X C) (Sum.elim D W)) (nmb N1 M1 c ι β O u) = Sum.elim (gv N1 M1 c X (Sum.elim C D)) (fun o => (W o).vec) u := by
  rcases u with (t | r | (i | b) | d) | o <;> rfl

/-- ONE LATTICE FOR ALL CLASSES -/
theorem Host.lat [Finite ι] [Finite β] [Finite O] (H : Host N1 M1 pl ξ C nb mb t0 r0 fb D W P Q zD zO zA) (y y' : Y) (φ : Dual ℝ E5)
    (h : ∀ u : VV (ι ⊕ β) N1 M1 (Fintype.card Λ) ⊕ O, 0 ≤ φ (Sum.elim (gv N1 M1 (Fintype.card Λ) (XF (ξ y)) (Sum.elim (C y) (D y))) (fun o => (W y o).vec) u)) :
    ∃ φ' : Dual ℝ E5, (∀ u, 0 ≤ φ' (Sum.elim (gv N1 M1 (Fintype.card Λ) (XF (ξ y')) (Sum.elim (C y') (D y'))) (fun o => (W y' o).vec) u)) ∧
      ∀ u, φ' (Sum.elim (gv N1 M1 (Fintype.card Λ) (XF (ξ y')) (Sum.elim (C y') (D y'))) (fun o => (W y' o).vec) u) = 0 ↔ φ (Sum.elim (gv N1 M1 (Fintype.card Λ) (XF (ξ y)) (Sum.elim (C y) (D y))) (fun o => (W y o).vec) u) = 0 := by
  have : NeZero nb := ⟨by have := H.W.hn; omega⟩
  have : NeZero mb := ⟨by have := H.W.hm; omega⟩
  obtain ⟨φ', h1, h2⟩ := win_lattice (H.emb y) (H.emb y') (H.K.same' y y') (H.W.hf y) (H.W.hf y') H.W.hn H.W.hg H.W.hm (fun t r ht hr a => by
    have aD : ∀ b, 0 < (D y b).F (fb y t) ((r0 + r : ℕ) : ℝ) := fun b => a (.inl b)
    rintro (b | o)
    · have s := H.W.same y y' b t r ht hr
      exact lt_of_le_of_ne (not_lt.1 fun k => absurd (s.1.2 k) (not_lt.2 (aD b).le)) fun k => (aD b).ne' (s.2.2 k.symm)
    · have aD' : ∀ b, 0 ≤ (D y' b).F (fb y' t) ((r0 + r : ℕ) : ℝ) := fun b => not_lt.1 fun k => absurd ((H.W.same y y' b t r ht hr).1.2 k) (not_lt.2 (aD b).le)
      exact lt_of_le_of_ne (H.W.wnn y' o t r ht hr aD') fun k => (a (.inr o)).ne' (H.W.wz y' y o t r ht hr aD' k.symm)) (H.W.lat y y') φ
    (fun v => by obtain ⟨u, rfl⟩ := nmb_surj v; rw [nmb_vec]; exact h u)
  exact ⟨φ', fun u => by rw [← nmb_vec]; exact h1 _, fun u => by rw [← nmb_vec, ← nmb_vec]; exact h2 _⟩

/-- the vectors of the base at which the form of a pin is 0 -/
def zP (N1 M1 c : ℕ) (ι : Type) (nb t0 : ℕ) (zD : J → β → Prop) (zA : J → ℕ → Prop) (j : J) : VV (ι ⊕ β) N1 M1 c → Prop
  | .inl t => (t0 ≤ t.val ∧ t.val + 1 < t0 + nb) ∧ zA j (t.val - t0)
  | .inr (.inl _) => False
  | .inr (.inr (.inl (.inl _))) => False
  | .inr (.inr (.inl (.inr b))) => zD j b
  | .inr (.inr (.inr _)) => False

theorem Host.yval (H : Host N1 M1 pl ξ C nb mb t0 r0 fb D W P Q zD zO zA) (y : Y) (j : J) (v : VV (ι ⊕ β) N1 M1 (Fintype.card Λ)) :
    0 ≤ T (P y j) (Q y j) (gv N1 M1 (Fintype.card Λ) (XF (ξ y)) (Sum.elim (C y) (D y)) v) ∧ (T (P y j) (Q y j) (gv N1 M1 (Fintype.card Λ) (XF (ξ y)) (Sum.elim (C y) (D y)) v) = 0 ↔ zP N1 M1 (Fintype.card Λ) ι nb t0 zD zA j v) := by
  have hn := H.W.hn; have hm := H.W.hm
  obtain ⟨p1, p2⟩ := H.W.pA y j
  have q1 : PG mb (fun r => ((r0 + r : ℕ) : ℝ)) (Q y j) := fun r hr => (H.W.pB y j r hr).le
  obtain ⟨S1, S2⟩ := (H.emb y).sides (H.W.hf y) hn H.W.hg hm p1 q1 p2 (H.W.pB y j _ (by omega))
  have ps := fun c => (H.emb y).pos (H.W.hf y) hn H.W.hg hm c p1 q1
  rcases v with t | r | (i | b) | d
  · rw [T_A]
    have x := S1 _ (ZMod.val_lt t)
    show _ ∧ (_ ↔ (t0 ≤ t.val ∧ t.val + 1 < t0 + nb) ∧ zA j (t.val - t0))
    split_ifs at x with l
    · rw [x]
      exact ⟨p1 _ (by omega), (H.W.pz y j _ (by omega)).trans ⟨fun q => ⟨l, q⟩, fun q => q.2⟩⟩
    · exact ⟨x.le, fun q => absurd q x.ne', fun q => absurd q.1 l⟩
  · rw [T_B]
    have x := S2 _ (ZMod.val_lt r)
    have : 0 < sv (mm M1) (fun k => (k : ℝ)) r.val (Q y j) := by
      split_ifs at x with l
      · rw [x]; exact H.W.pB y j _ (by omega)
      · exact x
    exact ⟨this.le, fun q => absurd q this.ne', fun q => q.elim⟩
  · exact ⟨(ps (.inl i)).le, fun q => absurd q (ps (.inl i)).ne', fun q => q.elim⟩
  · exact H.W.dj y j b
  · exact ⟨(ps (.inr d)).le, fun q => absurd q (ps (.inr d)).ne', fun q => q.elim⟩

/-- the valid cells of the family -/
abbrev Cl {Λ Y ι β : Type} [Fintype Λ] (N1 M1 : ℕ) (ξ : Y → Λ → ℝ) (C : Y → ι → Ell) (D : Y → β → Ell) (y0 : Y) : Type :=
  {p : ZMod (N1 + Fintype.card Λ + 100 + 1) × ZMod (mm M1) // okc N1 M1 (Fintype.card Λ) (XF (ξ y0)) (Sum.elim (C y0) (D y0)) p.1 p.2}

/-- different classes have different columns -/
theorem Host.dist (H : Host N1 M1 pl ξ C nb mb t0 r0 fb D W P Q zD zO zA) {y y' : Y} (ne : y ≠ y') : ∃ t, t < N1 + Fintype.card Λ + 100 + 1 ∧ col N1 (XF (ξ y)) t ≠ col N1 (XF (ξ y')) t := by
  by_contra k
  push Not at k
  refine ne (H.K.inj y y' fun a => ?_)
  obtain ⟨t, h1, h2⟩ := H.K.nm.col_of y (τ := .inr a) trivial
  obtain ⟨τ, -, e1, e2⟩ := H.K.nm.col_tau y y' h1
  have : τ = .inr a := H.K.nm.cv_inj y (by rw [← e1, h2])
  rw [this, ← k t h1] at e2
  exact h2.symm.trans e2

/-- THE CONFIGURATION OF STATEMENT L1 -/
theorem Host.conf [Finite ι] [Finite β] [Finite O] (H : Host N1 M1 pl ξ C nb mb t0 r0 fb D W P Q zD zO zA) (y0 : Y) :
    Conf (fun y => gv N1 M1 (Fintype.card Λ) (XF (ξ y)) (Sum.elim (C y) (D y))) (fun y (p : Cl N1 M1 ξ C D y0) => TL (PT4.Arith.pt (col N1 (XF (ξ y)) p.1.1.val)) (PT4.Arith.pt (p.1.2.val : ℝ))) (fun y o => (W y o).vec) (fun y j => TL (P y j) (Q y j))
      (fun p v => Incc N1 M1 (Fintype.card Λ) (XF (ξ y0)) (Sum.elim (C y0) (D y0)) p.1.1 p.1.2 v) (fun p o => (W y0 o).F (col N1 (XF (ξ y0)) p.1.1.val) (p.1.2.val : ℝ) = 0) (zP N1 M1 (Fintype.card Λ) ι nb t0 zD zA) zO := by
  have sys := H.sysJ
  have crd := H.K.nm.card
  have t2 := H.t2; have r2 := H.r2; have r1 := H.r1; have t1 := H.t1
  have hn := H.W.hn; have hm := H.W.hm
  have m1 : r0 + mb < mm M1 := by simp only [mm]; omega
  have o' : ∀ y (p : Cl N1 M1 ξ C D y0), okc N1 M1 (Fintype.card Λ) (XF (ξ y)) (Sum.elim (C y) (D y)) p.1.1 p.1.2 := fun y p => (okc_same (H.sameJ y0 y) _ _).1 p.2
  have i' : ∀ y (p : Cl N1 M1 ξ C D y0) v, Incc N1 M1 (Fintype.card Λ) (XF (ξ y)) (Sum.elim (C y) (D y)) p.1.1 p.1.2 v ↔ Incc N1 M1 (Fintype.card Λ) (XF (ξ y0)) (Sum.elim (C y0) (D y0)) p.1.1 p.1.2 v := fun y p v => incc_same (H.sameJ y y0) _ _ v
  have fc := fun y (p : Cl N1 M1 ξ C D y0) v => PT4.Face.J.form_c (sys y) (crd y) (o' y p) v
  -- a cell of the window that is valid for D
  have okb : ∀ y t r, t < nb → r < mb → (∀ b, 0 ≤ (D y b).F (fb y t) ((r0 + r : ℕ) : ℝ)) → okc N1 M1 (Fintype.card Λ) (XF (ξ y)) (Sum.elim (C y) (D y)) ((t0 + t : ℕ) : ZMod (N1 + Fintype.card Λ + 100 + 1)) ((r0 + r : ℕ) : ZMod (mm M1)) := by
    intro y t r ht hr hv κ
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega), H.ef y t ht]
    rcases κ with (i | b) | d
    · exact (H.free y i t r ht hr).le
    · exact hv b
    · exact (H.freeE y (.inr d) t r ht hr).le
  refine
    { spn := fun y => PT4.Face.J.spans_c (sys y) (crd y)
      cv := fun y p v => ⟨(fc y p v).1, (fc y p v).2.trans (i' y p v)⟩
      cw := fun y p o => ?_
      yv := fun y j v => H.yval y j v
      yw := fun y j o => H.W.wj y j o
      kv := fun y v e h => PT4.Face.J.ker_c (sys y) (crd y) v e fun t r o i => h ⟨(t, r), (okc_same (H.sameJ y y0) _ _).1 o⟩ ((i' y ⟨(t, r), (okc_same (H.sameJ y y0) _ _).1 o⟩ v).1 i)
      ov := fun v => ?_
      iv := fun v v' h => PT4.Face.J.known_c (sys y0) (crd y0) v v' fun t r o i => h ⟨(t, r), o⟩ i
      ky := fun y j L h => H.W.ky y j L (fun t ht hz => ?_) fun b hb => h (.inr (.inr (.inl (.inr b)))) hb
      oy := fun j => ⟨.inr (.inl 0), fun q => q⟩
      kw := fun y o e h1 h2 => H.W.kw y o e (fun t r ht hr hv h0 => ?_) h2
      ow := fun o => ?_
      iw := fun y o o' l h => H.W.inj y o o' l h
      iwv := fun y o v l h => ?_
      lat := fun y y' φ h => H.lat y y' φ h
      rig := fun G F hF => ?_
      dist := fun y y' hs => ?_ }
  · show 0 ≤ T _ _ _ ∧ (T _ _ _ = 0 ↔ _)
    rw [T_vec]
    exact ⟨(H.wval y o (o' y p)).1, (H.wval y o (o' y p)).2 y0, (H.wval y0 o p.2).2 y⟩
  · obtain ⟨t, r, o, i⟩ := PT4.Face.J.out_c (sys y0) (crd y0) v
    exact ⟨⟨(t, r), o⟩, i⟩
  · -- a side of the window at a pin
    have vt : ((t0 + t : ℕ) : ZMod (N1 + Fintype.card Λ + 100 + 1)).val = t0 + t := ZMod.val_natCast_of_lt (by omega)
    have := h (.inl ((t0 + t : ℕ) : ZMod (N1 + Fintype.card Λ + 100 + 1))) (by
      show (_ ∧ _) ∧ zA j _
      rw [vt]; exact ⟨by omega, by rwa [show t0 + t - t0 = t by omega]⟩)
    have ev : gv N1 M1 (Fintype.card Λ) (XF (ξ y)) (Sum.elim (C y) (D y)) (.inl ((t0 + t : ℕ) : ZMod (N1 + Fintype.card Λ + 100 + 1))) = sdv nb (fb y) t := by
      show ![_, _, _, _, _] = ![_, _, _, _, _]
      have es : ∀ l, side (N1 + Fintype.card Λ + 100 + 1) (col N1 (XF (ξ y))) (t0 + t) l = side nb (fb y) t l := fun l => by
        have e1 := H.ef y t (by omega)
        have e2 := H.ef y (t + 1) ht
        rw [← Nat.add_assoc] at e2
        simp only [side, show t0 + t + 1 < N1 + Fintype.card Λ + 100 + 1 by omega, ht, ite_true, e1, e2]
      rw [vt, es, es, es]
    rw [ev] at this; exact this
  · have ok := okb y t r ht hr hv
    have p : Cl N1 M1 ξ C D y0 := ⟨(_, _), (okc_same (H.sameJ y y0) _ _).1 ok⟩
    have v1 : ((t0 + t : ℕ) : ZMod (N1 + Fintype.card Λ + 100 + 1)).val = t0 + t := ZMod.val_natCast_of_lt (by omega)
    have v2 : ((r0 + r : ℕ) : ZMod (mm M1)).val = r0 + r := ZMod.val_natCast_of_lt (by omega)
    have := h1 ⟨(_, _), (okc_same (H.sameJ y y0) _ _).1 ok⟩ ((H.wval y o ok).2 y0 (by rw [v1, v2, H.ef y t ht]; exact h0))
    have k : T (PT4.Arith.pt (col N1 (XF (ξ y)) ((t0 + t : ℕ) : ZMod (N1 + Fintype.card Λ + 100 + 1)).val)) (PT4.Arith.pt (((r0 + r : ℕ) : ZMod (mm M1)).val : ℝ)) e = 0 := this
    rw [v1, v2, H.ef y t ht] at k
    exact k
  · obtain ⟨t, ok⟩ := PT4.Face.J.row_c (sys y0) (crd y0) 0
    refine ⟨⟨(t, 0), ok⟩, fun q => ?_⟩
    have := (H.emb y0).out (.inr o) (ZMod.val_lt t) (r := (0 : ZMod (mm M1)).val) (ZMod.val_lt _) (by rw [ZMod.val_zero]; omega)
    exact this.ne' q
  · obtain ⟨la, mu⟩ := H.W.posW y o
    have h : (W y o).vec = l • gv N1 M1 (Fintype.card Λ) (XF (ξ y)) (Sum.elim (C y) (D y)) v := h
    rcases v with t | r | κ
    · have := congrFun h 4
      simp [gvec, Ell.vec] at this
      linarith
    · have := congrFun h 2
      simp [gvec, Ell.vec] at this
      linarith
    · -- a cap of the core is > 0 at the hole of W
      have other : ∀ w : Ell, 0 < w.la → (∀ t r, t < nb → r < mb → 0 < w.F (fb y t) ((r0 + r : ℕ) : ℝ)) → (W y o).vec = l • w.vec → False := by
        intro w wl wp h
        obtain ⟨t, r, ht, hr, neg⟩ := H.W.hole y (.inr o)
        have neg : (W y o).F (fb y t) ((r0 + r : ℕ) : ℝ) < 0 := neg
        have q := wp t r ht hr
        have e2 : (W y o).la = l * w.la := by simpa [Ell.vec] using congrFun h 2
        have l0 := pos_of_mul_pos_left (by rw [← e2]; exact la) wl.le
        rw [← T_vec, h, T_smul, T_vec] at neg
        linarith [mul_pos l0 q]
      rcases κ with (i | b) | d
      · exact other (C y i) ((sys y).ell (.inl i)).1 (fun t r ht hr => H.free y i t r ht hr) h
      · exact H.W.new y o b l h
      · exact other _ ((H.K.grid y).pos (.inr d)).1 (fun t r ht hr => H.freeE y (.inr d) t r ht hr) h
  · classical
    let F' : ZMod (N1 + Fintype.card Λ + 100 + 1) → ZMod (mm M1) → Dual ℝ (ℝ × (Fin 4 → ℝ)) := fun t r => if o : okc N1 M1 (Fintype.card Λ) (XF (ξ y0)) (Sum.elim (C y0) (D y0)) t r then F ⟨(t, r), o⟩ else 0
    have eF : ∀ p : Cl N1 M1 ξ C D y0, F' p.1.1 p.1.2 = F p := fun p => dite_eq_left p.2
    obtain ⟨a, Ψ, ⟨s', hs'⟩, h3⟩ := PT4.Face.J.rig_c (sys y0) (crd y0) (fun a => ∃ y', ∀ t, a t = PT4.Arith.pt (col N1 (XF (ξ y')) t.val)) (H.rigJ y0) G F' fun t r o v => by
      rw [show F' t r = F ⟨(t, r), o⟩ from eF ⟨(t, r), o⟩]; exact hF ⟨(t, r), o⟩ v
    refine ⟨s', Ψ, fun p => ?_⟩
    obtain ⟨k, k0, hk⟩ := h3 p.1.1 p.1.2 p.2
    refine ⟨k, k0, fun x => ?_⟩
    rw [← eF p, hk, hs']; rfl
  · rintro ⟨g, k, hg⟩
    obtain ⟨t, ht, ne⟩ := H.dist hs
    refine ne (col_core (n := N1 + Fintype.card Λ + 100 + 1) (m := mm M1) (by omega) (by simp only [mm]; omega) (H.K.input.small y) (H.K.input.small y') (E := EE N1 M1 (Fintype.card Λ) (XF (ξ y)) (Sum.elim (C y) (D y))) (E' := EE N1 M1 (Fintype.card Λ) (XF (ξ y')) (Sum.elim (C y') (D y')))
      g.toLinearMap (fun v => (k v)⁻¹) (fun v => inv_pos.2 (hg v).1) (fun v => ?_) t ht)
    have := (hg v).2
    show g _ = _
    rw [show gvec (N1 + Fintype.card Λ + 100 + 1) (mm M1) (col N1 (XF (ξ y'))) (fun k => (k : ℝ)) (EE N1 M1 (Fintype.card Λ) (XF (ξ y')) (Sum.elim (C y') (D y'))) v = k v • g (gvec (N1 + Fintype.card Λ + 100 + 1) (mm M1) (col N1 (XF (ξ y))) (fun k => (k : ℝ)) (EE N1 M1 (Fintype.card Λ) (XF (ξ y)) (Sum.elim (C y) (D y))) v) from this,
      smul_smul, inv_mul_cancel₀ (hg v).1.ne', one_smul]

end

end PT4.Fb
