/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyDim.Known
public import Library.FacetFamilyDim.Winreg
public import Library.FacetEveryDimension.Box

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
For a family g(y) over S, regular over Q, with the strict conditions and one window lattice, and each N there are bases with more than N columns, with one lattice of the whole lists, all vectors regular over Q in y, and the field clause of `familyBaseR`.

THE FAMILY OF BASES FOR A BASIC SET S: `boxesR`.

Notes on the statements. The pins have rational places. No cited theorem.

=== STATEMENTS
* boxesR : Here d = r + 4 and the vectors are in R^(r+5), for any r >= 0. For a regular family over a non-empty basic set with the strict conditions and one window lattice there is, for each N, a family of bases with more than N columns whose box is the window; the whole lists have one face lattice, regular vectors and the field clause (`boxesR`).
-/

/-! # Facet family dim: box

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

namespace PT4.Fdm.W

open PT4.Dm PT4.Dm.W PT4.Fdm

open PT4.Dim (F5 FF Ix Base)

open PT4.Dim.Lay (slp lnk)

open PT4.Cls (Inc1 PG Grid)

open PT4.Arith (pt side Ell)

open PT4.Fb (Emb)

open PT4.Fp

open PT4.Fm (IsRat)

section

variable {r nb : ℕ} {J C : Type} {d : Pd r J} {A : Dat r J nb} {W Δ B : ℕ} {q : J → C}

/-- THE FAMILY FOR A BASIC SET -/
theorem boxesR {T : Type} [Fintype T] (Es Hs : Finset (MvPolynomial T ℚ)) (hne : (Basic Es Hs).Nonempty) [Finite J] [Finite C] (P : Par d A W Δ B) (Pn : Pins d q) (sq : ∀ j l, IsRat (d.s j l)) (N : ℕ) (g : Basic Es Hs → C → FF r)
    (am : ∀ c m, Reg Es Hs fun s => (g s c).1 m) (as : ∀ c j, Reg Es Hs fun s => (g s c).2 j)
    (hD : ∀ s, Hts Δ (dg d q (g s))) (bd : ∀ s c, Bd W (g s c)) (pin : ∀ s j c, c ≠ q j → 0 < d.pin j (d.hgt j (g s (q j))) (g s c)) (lat : ∀ s s', SameL (wl d q A (g s)) (wl d q A (g s'))) :
    ∃ (n m : ℕ) (κ : Type) (_ : Finite κ) (f : Basic Es Hs → ℕ → ℝ) (gg : ℕ → ℝ) (E : Basic Es Hs → κ → Ell) (ok : ZMod n → ZMod m → Prop) (a0 c0 : ℕ) (x : Basic Es Hs → J × Fin (r + 2) × Fin 6 → ℝ),
      N < n ∧ MovFam n m f gg E ok x A.hh ∧ (∀ s, Mb d A W Δ B q (g s) n m a0 c0 (f s) gg (E s) ok) ∧ (OneLat fun s => XX d A q (g s) n m (f s) gg (E s) ok) ∧
      (∀ u, (∀ a, Reg Es Hs fun s => (XX d A q (g s) n m (f s) gg (E s) ok u).1 a) ∧ ∀ j, Reg Es Hs fun s => (XX d A q (g s) n m (f s) gg (E s) ok u).2 j) ∧
      ∀ (y : Basic Es Hs) (Ψ : F5 ≃ₗ[ℝ] F5) (k : ZMod n ⊕ ZMod m ⊕ κ → ℝ) (w : ZMod n ⊕ ZMod m ⊕ κ → F5), (∀ v, 0 < k v ∧ w v = k v • Ψ (PT4.Cls.gvec n m (f y) gg (E y) v)) → ∀ l : F5, (∀ v, 0 < l ⬝ᵥ PT4.Cls.gvec n m (f y) gg (E y) v) →
        ∀ L : Subfield ℝ, (∀ v a, w v a ∈ L) → ∀ i, y.1 i ∈ L := by
  obtain ⟨b1, b2, b3, b4⟩ := big P
  have W0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have Δ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have B0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have H0 : (0 : ℝ) < A.hh := by linarith
  let x : Basic Es Hs → J × Fin (r + 2) × Fin 6 → ℝ := fun s a => mcol d A.ka A.ρ (dg d q (g s) a.1) a.1 a.2.1 a.2.2
  have xb : ∀ s a, (d.u a.1 : ℝ) < x s a ∧ x s a < d.u a.1 + 1 / 2 := fun s a => mcol_bd P (hD s a.1).1 (hD s a.1).2 (Pn.s01 a.1) a.2.1 a.2.2
  have bu : ∀ j, -(B : ℝ) ≤ d.u j ∧ (d.u j : ℝ) ≤ B := fun j => abs_le.1 (by exact_mod_cast P.bu j)
  have xh : ∀ s a, |x s a| < A.hh := fun s a => by
    have := xb s a; have := bu a.1
    rw [abs_lt]; constructor <;> linarith
  have ord : ∀ s s' a a', x s a ≤ x s a' → x s' a ≤ x s' a' := fun s s' a a' h => by
    have e : ∀ s a, x s a = cval d A (dg d q (g s)) (A.e (A.e.symm (.inr a))) := fun s a => by rw [Equiv.apply_symm_apply]; rfl
    rw [e, e] at h ⊢
    exact (P.mono _ (hD s')).le_iff_le.2 ((P.mono _ (hD s)).le_iff_le.1 h)
  have dr := dg_reg (q := q) sq am as fun s c => (bd s c).2.1.ne'
  have r9 : ∀ s j i, 9 ≤ 5 * kp d A.ρ (dg d q (g s) j) j i := fun s j i => by
    have a := (kp_bd P (hD s j).1 (hD s j).2 (Pn.s01 j) i).1
    have b := (P.sz i).r1
    nlinarith
  obtain ⟨n, m, κ, hκ, f, gg, E, ok, nN, M, ratg, regf, regE, fld⟩ := familyBaseR T Es Hs hne (J × Fin (r + 2) × Fin 6) x (fun a => mcol_reg sq A.ka A.ρ (dr a.1) a.1 a.2.1 (fun s => r9 s a.1 a.2.1) a.2.2) (fun a => d.u a.1) (fun s a => ⟨(xb s a).1, by have := (xb s a).2; linarith⟩) ord A.hh N
    fun s a => (xh s a).trans (by linarith)
  obtain ⟨s0⟩ : Nonempty (Basic Es Hs) := hne.to_subtype
  -- the box
  have hhz : |(A.hh : ℤ)| ≤ 2 * A.hh + 3 := by rw [Nat.abs_cast]; omega
  obtain ⟨t0, ht0, f0⟩ := M.int (-(A.hh : ℤ)) (by rw [abs_neg]; exact hhz)
  obtain ⟨t1, ht1, f1⟩ := M.int (A.hh : ℤ) hhz
  obtain ⟨r0, hr0, g0⟩ := M.row (-(A.hh : ℤ)) (by rw [abs_neg]; exact hhz)
  obtain ⟨r1, hr1, g1⟩ := M.row (A.hh : ℤ) hhz
  push_cast at f0 f1 g0 g1
  have finc : ∀ s, Inc1 n (f s) := fun s => (M.grid s).hf
  have ginc : Inc1 m gg := (M.grid s0).hg
  have lt_of : ∀ {N : ℕ} {F : ℕ → ℝ}, Inc1 N F → ∀ {a b : ℕ}, a < N → b < N → F a ≤ F b → a ≤ b := by
    intro N F hF a b ha hb h
    by_contra c; exact absurd (hF b a (not_le.1 c) ha) (not_lt.2 h)
  have t01 : t0 ≤ t1 := lt_of (finc s0) ht0 ht1 (by rw [f0, f1]; linarith)
  have r01 : r0 ≤ r1 := lt_of ginc hr0 hr1 (by rw [g0, g1]; linarith)
  -- the columns of the box are those of the window
  have cols : ∀ s, t1 - t0 + 1 = nb ∧ ∀ t < t1 - t0 + 1, f s (t0 + t) = fw d A (dg d q (g s)) (0 + t) := fun s => by
    refine enum_uniq (fun a b ab hb => finc s _ _ (by omega) (by omega)) (fun a b ab hb => by rw [Nat.zero_add, Nat.zero_add]; exact fw_inc P (hD s) a b ab hb) (fun t ht => ?_) fun t ht => ?_
    · have lo : -(A.hh : ℝ) ≤ f s (t0 + t) := by
        rw [← f0 s]
        rcases Nat.eq_zero_or_pos t with rfl | c
        · exact le_rfl
        · exact (finc s _ _ (by omega) (by omega)).le
      have hi : f s (t0 + t) ≤ A.hh := by
        rw [← f1 s]
        rcases (show t0 + t ≤ t1 by omega).eq_or_lt with c | c
        · rw [c]
        · exact (finc s _ _ c ht1).le
      rcases M.onlyc s (t0 + t) (by omega) ((abs_le.2 ⟨lo, hi⟩).trans (by linarith)) with ⟨j, hj⟩ | ⟨a, ha⟩
      · rw [hj s] at lo hi ⊢
        obtain ⟨u, hu, e⟩ := col_int d A (dg d q (g s)) (w := j) (abs_le.2 ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩)
        exact ⟨u, hu, by rw [Nat.zero_add]; exact e⟩
      · rw [ha s]
        exact ⟨_, (A.e.symm (.inr a)).2, by rw [Nat.zero_add, fw_e]; rfl⟩
    · rw [Nat.zero_add]
      have key : ∃ t' < n, f s t' = fw d A (dg d q (g s)) t ∧ |f s t'| ≤ A.hh := by
        rw [fw_at _ ht]
        rcases A.e ⟨t, ht⟩ with i | a
        · have i2 := i.2
          have e : cval d A (dg d q (g s)) (.inl i) = (((i : ℕ) : ℤ) - A.hh : ℤ) := by show ((i : ℕ) : ℝ) - A.hh = _; push_cast; ring
          have ab : |(((i : ℕ) : ℤ) - A.hh : ℤ)| ≤ A.hh := by rw [abs_le]; omega
          obtain ⟨t', h1, h2⟩ := M.int (((i : ℕ) : ℤ) - A.hh) (ab.trans (by omega))
          exact ⟨t', h1, by rw [h2 s, e], by rw [h2 s]; exact_mod_cast ab⟩
        · obtain ⟨t', h1, h2⟩ := M.mov a
          exact ⟨t', h1, by rw [h2 s]; rfl, by rw [h2 s]; exact (xh s a).le⟩
      obtain ⟨t', h1, h2, h3⟩ := key
      obtain ⟨lo, hi⟩ := abs_le.1 h3
      have a1 := lt_of (finc s) ht0 h1 (by rw [f0]; exact lo)
      have a2 := lt_of (finc s) h1 ht1 (by rw [f1]; exact hi)
      exact ⟨t' - t0, by omega, by rw [Nat.add_sub_cancel' a1]; exact h2⟩
  have rows : r1 - r0 + 1 = 2 * A.hh + 1 ∧ ∀ t < r1 - r0 + 1, gg (r0 + t) = gw A (0 + t) := by
    refine enum_uniq (fun a b ab hb => ginc _ _ (by omega) (by omega)) (fun a b ab hb => by rw [Nat.zero_add, Nat.zero_add]; exact gw_inc a b ab hb) (fun t ht => ?_) fun t ht => ?_
    · have lo : -(A.hh : ℝ) ≤ gg (r0 + t) := by
        rw [← g0]
        rcases Nat.eq_zero_or_pos t with rfl | c
        · exact le_rfl
        · exact (ginc _ _ (by omega) (by omega)).le
      have hi : gg (r0 + t) ≤ A.hh := by
        rw [← g1]
        rcases (show r0 + t ≤ r1 by omega).eq_or_lt with c | c
        · rw [c]
        · exact (ginc _ _ c hr1).le
      obtain ⟨j, hj⟩ := M.onlyr (r0 + t) (by omega) ((abs_le.2 ⟨lo, hi⟩).trans (by linarith))
      rw [hj] at lo hi ⊢
      obtain ⟨c, hc, e⟩ := row_int (A := A) (w := j) (abs_le.2 ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩)
      exact ⟨c, hc, by rw [Nat.zero_add]; exact e⟩
    · rw [Nat.zero_add]
      have ab : |((t : ℤ) - A.hh : ℤ)| ≤ A.hh := by rw [abs_le]; omega
      obtain ⟨t', h1, h2⟩ := M.row ((t : ℤ) - A.hh) (ab.trans (by omega))
      have h3 : |gg t'| ≤ A.hh := by rw [h2]; exact_mod_cast ab
      obtain ⟨lo, hi⟩ := abs_le.1 h3
      have a1 := lt_of ginc hr0 h1 (by rw [g0]; exact lo)
      have a2 := lt_of ginc h1 hr1 (by rw [g1]; exact hi)
      exact ⟨t' - r0, by omega, by rw [Nat.add_sub_cancel' a1, h2]; unfold gw; push_cast; ring⟩
  obtain ⟨n3, m3⟩ := nb3 P
  have nbe := (cols s0).1
  have mbe := rows.1
  have colE : ∀ s, ∀ t < nb, f s (t0 + t) = fw d A (dg d q (g s)) t := fun s t ht => by have := (cols s).2 t (by omega); rwa [Nat.zero_add] at this
  have rowE : ∀ t < 2 * A.hh + 1, gg (r0 + t) = gw A t := fun t ht => by have := rows.2 t (by omega); rwa [Nat.zero_add] at this
  have Bx : Box n m f gg A.hh t0 nb r0 (2 * A.hh + 1) :=
    { hn := n3, hm := m3, tn := by omega, rm := by omega
      c := fun s => ⟨f0 s, by rw [show t0 + (nb - 1) = t1 by omega]; exact f1 s⟩
      r := ⟨g0, by rw [show r0 + (2 * A.hh + 1 - 1) = r1 by omega]; exact g1⟩ }
  have hh3 : (A.hh : ℝ) ≤ 2 * A.hh + 3 := by linarith
  have em : ∀ s, Emb n m nb (2 * A.hh + 1) t0 r0 (f s) gg (fw d A (dg d q (g s))) (gw A) (E s) (fun e : Empty => (e.elim : Ell)) := fun s => by
    have e := M.emb hh3 Bx s
    exact { G := e.G, t1 := e.t1, t2 := e.t2, r1 := e.r1, r2 := e.r2, ef := colE s, eg := rowE, bd := fun k => k.elim, bA := fun k => k.elim, bB := fun k => k.elim
            free := fun c t r ht hr => by rw [← colE s t ht, ← rowE r hr]; exact e.free c t r ht hr }
  refine ⟨n, m, κ, hκ, f, gg, E, ok, t0, r0, x, nN, M, fun s => ⟨P, Pn, hD s, bd s, pin s, em s, M.good s, M.dist s, M.av s⟩, ?_, fun u => gb_reg (by omega) (by omega) regf (fun t _ => ratg t) regE (fun l => wL_reg sq am as dr l) u, fld⟩
  refine whole (Basic Es Hs) (J × Fin (r + 2) × Fin 6) κ (Kp r J ⊕ C) n m f gg E ok x A.hh M A.hh H0 hh3 t0 nb r0 (2 * A.hh + 1) Bx r (fun s => wL d A (dg d q (g s)) (g s)) ?_ ?_
  · intro s p q' τ hp hq _ hτ a ha
    exact place P (hD s) Pn.s01 (bd s) (PT4.Fk.pg_sq (finc s) (by omega) hp) (PT4.Fk.pg_sq ginc (by omega) hq) hτ a ha
  · intro s s' φ hφ
    have e : ∀ s, wlist f gg t0 nb r0 (2 * A.hh + 1) (fun s => wL d A (dg d q (g s)) (g s)) s = wl d q A (g s) := fun s => gbase_congr (by omega) (by omega) (colE s) rowE _ _
    rw [e] at hφ ⊢
    simp only [e]
    exact (lat s s').1 φ hφ

end

end PT4.Fdm.W
