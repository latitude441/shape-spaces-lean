/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.BasicSys.Defs
public import Library.Classes.Cone
public import Library.Classes.Lattice
public import Library.Classes.Model
public import Library.DimFour.Defs
public import Library.FacetAllDim.Def
public import Library.FacetAllDim.LayDef
public import Library.FacetEveryDimension.BaseDefs
public import Library.FacetEveryDimension.Box
public import Library.FacetEveryDimension.HostRank
public import Library.FacetEveryDimension.Whole
public import Library.FacetEveryDimension.Win
public import Library.FacetEveryDimension.WinDefs
public import Library.FacetFamilyDim.Cap
public import Library.FacetFamilyDim.HostRank
public import Library.FacetFamilyDim.Known
public import Library.FacetFamilyDim.Local
public import Library.FacetFamilyDim.Win
public import Library.FacetFamilyDim.WinDefs
public import Library.FacetFamilyDim.Winreg
public import Library.FacetFamilyEveryType.Core
public import Library.FacetFamilyEveryType.Framered
public import Library.FacetFamilyEveryType.Regcore
public import Library.FacetFamilyEveryType.Reghost
public import Library.FacetFamilyEveryType.StepDefs
public import Library.FacetGeneric.Lattice
public import Library.FacetGeneric.Shift
public import Library.FacetK.Conf
public import Library.FacetK.Loc
public import Library.FacetLists.Reg
public import Library.NamelessSpaces.StrongWindow
public import Library.NumberFields.Defs
public import Library.NumberFields.Reduct
public import Library.PerClass.Core
public import Library.Polytopes.PairsDefs
public import Library.LargeHosts.List
public import Library.NamelessSpaces.StrongShape

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`boxesP`. Let a regular family of data for the window over a basic set S be given. The window columns are u_j plus small regular numbers, with u_j divisible by 12. Take the base host `baseP` for these columns. Put the steep caps, the vectors of the star and the linking caps at the centre (k₀, b₀): the shift w ↦ w(x + k₀, z + b₀; s) is a linear bijection of the space of functions x, x², z, z², 1, s_i. It takes the list of the host to the list with the centre (0, 0). For that list the window proof applies: the steep caps and the pins fix the vectors of the star, and the linking caps connect the coordinates s_i with the frame. The region where an upper cap of the first sort is ≤ 0 is in the box of half width H' by the choice of the numbers in `parP`.

Notes on the statements. No cited theorem. The first part of the conclusion says that the vectors of the window proof with the centre (0, 0) are the shifted vectors of the list; so nothing is lost and nothing is added.

=== STATEMENTS
* boxesP : the family of hosts for a basic set, in the printed base host, with one shape for all sizes N₁, M₁ ≥ L.
* the lemmas on `sh` : the shift of the centre (k₀, b₀) to (0, 0) and its action on the lists.
-/

/-! # Hosts of every large size: the family over a basic set -/

open Module Matrix PT4.Ari

namespace PT4.Fdm.W.Big
open PT4.Dm PT4.Dm.W PT4.Fdm PT4.Fdm.W
open PT4.Dim (F5 FF Ix Base)
open PT4.Dim.Lay (slp lnk)
open PT4.Cls (Inc1 PG Grid)
open PT4.Arith (pt side Ell)
open PT4.Red (T)
open PT4.Fb (Emb th mv Etr)
open PT4.Fp
open PT4.Fm (IsRat)
open PT4.Per (XF)

attribute [instance] Shape.fΛ Shape.fι

namespace Shape
variable {r : ℕ} {S KU : Type} (D : Shape r S KU)

end Shape

/-- the shift of the centre (k₀, b₀) to (0, 0): w ↦ w(x + k₀, z + b₀; s) -/
noncomputable def sh (r : ℕ) (k0 b0 : ℝ) : FF r ≃ₗ[ℝ] FF r := LinearEquiv.prodCongr (th (-k0) (-b0) _root_.one_pos) (LinearEquiv.refl ℝ (Fin r → ℝ))

theorem pnt_sh {r : ℕ} (k0 b0 : ℝ) (p q : ℝ × ℝ) (τ : Fin r → ℝ) (w : FF r) : pnt p q τ ((sh r k0 b0).symm w) = pnt (mv 1 (-k0) p) (mv 1 (-b0) q) τ w := by
  rw [pnt_apply, pnt_apply, PT4.Fb.T_sy _ _ _root_.one_pos]; rfl

theorem sh_one {r : ℕ} (k0 b0 : ℝ) : th (-k0) (-b0) _root_.one_pos PT4.Dim.one = PT4.Dim.one := by
  show PT4.Fb.thf 1 (-k0) (-b0) _ = _
  ext i; fin_cases i <;> simp [PT4.Fb.thf, PT4.Dim.one]

theorem sh_lk {r : ℕ} (k0 b0 m : ℝ) (j : Fin r) : (sh r k0 b0).symm (lnk m j) = lkP (k0 + m) b0 j := by
  rw [LinearEquiv.symm_apply_eq]
  refine Prod.ext ?_ rfl
  show _ = PT4.Fb.thf 1 (-k0) (-b0) _
  ext i; fin_cases i <;> simp [PT4.Fb.thf, lnk, lkP] <;> ring

/-- the base vectors after the shift -/
theorem gvec_sh {κ : Type} (n m : ℕ) (k0 b0 : ℝ) (f g : ℕ → ℝ) (E : κ → Ell) (i) : PT4.Cls.gvec n m (fun t => 1 * f t + -k0) (fun r => g r + -b0) (fun k => Etr 1 (-k0) (-b0) (E k)) i = th (-k0) (-b0) _root_.one_pos (PT4.Cls.gvec n m f g E i) := by
  have T_ext := @PT4.Fb.T_ext
  rcases i with t | r | i
  · apply (th (-k0) (-b0) _root_.one_pos).symm.injective
    refine T_ext fun x z => ?_
    rw [LinearEquiv.symm_apply_apply, PT4.Cls.T_A, ← PT4.Fb.T_sy, PT4.Cls.T_A, PT4.Fb.side_A (-k0) _root_.one_pos]; ring
  · apply (th (-k0) (-b0) _root_.one_pos).symm.injective
    refine T_ext fun x z => ?_
    rw [LinearEquiv.symm_apply_apply, PT4.Cls.T_B, ← PT4.Fb.T_sy, PT4.Cls.T_B, PT4.Fb.side_B]
  · exact PT4.Fb.Etr_vec _ _ _root_.one_pos _

section
variable {r nb nb0 : ℕ} {J C : Type} {d : Pd r J} {A : Dat r J nb} {A0 : Dat r J nb0} {W Δ B : ℕ} {q : J → C}

/-- THE FAMILY FOR A BASIC SET in the printed base host: as `boxesR`, with one shape for all N₁, M₁ ≥ L.
HAND PROOF. As for `boxesR`, with the printed base host `baseP` in place of the squeezed one: the window columns are u_j + small regular numbers, the steep caps, the vectors of the star and the linking caps are put at the centre (k₀, b₀) by the shift `sh`. The lemma `place` for the numbers A₀ gives the region of the upper caps of the first sort.
FIDELITY. The first part of the conclusion says that the vectors of the window proof (`XX`, centre (0, 0)) are the shifted vectors of the list `D.lst N1 M1 s`; so nothing is lost and nothing is added. -/
theorem boxesP {T : Type} [Fintype T] (Es Hs : Finset (MvPolynomial T ℚ)) (hne : (Basic Es Hs).Nonempty) [Fintype J] [Nonempty J] [Finite C] (P0 : Par d A0 W Δ B) (P : Par d A W Δ B) (eka : A.ka = A0.ka) (eρ : A.ρ = A0.ρ) (ehh : A.hh = A0.hh + 20 * r + 20) (eM : ∀ p, A.M p = A0.hh + 10 * jn p)
    (Pn : Pins d q) (sq : ∀ j l, IsRat (d.s j l)) (d12 : ∀ j, 12 ∣ d.u j) (g : Basic Es Hs → C → FF r)
    (am : ∀ c m, Reg Es Hs fun s => (g s c).1 m) (as : ∀ c j, Reg Es Hs fun s => (g s c).2 j)
    (hD : ∀ s, Hts Δ (dg d q (g s))) (bd : ∀ s c, Bd W (g s c)) (pin : ∀ s j c, c ≠ q j → 0 < d.pin j (d.hgt j (g s (q j))) (g s c)) (lat : ∀ s s', SameL (wl d q A (g s)) (wl d q A (g s'))) :
    ∃ D : Shape r (Basic Es Hs) (Kp r J ⊕ C), D.Ok ∧ ∀ N1 M1, D.L ≤ N1 → D.L ≤ M1 → ∃ (f : Basic Es Hs → ℕ → ℝ) (gg : ℕ → ℝ) (E : Basic Es Hs → D.Cp N1 M1 → Ell) (ok : ZMod (D.n N1) → ZMod (PT4.Arith.mm M1) → Prop) (a0 c0 : ℕ) (x : Basic Es Hs → J × Fin (r + 2) × Fin 6 → ℝ),
      (∀ s u, XX d A q (g s) (D.n N1) (PT4.Arith.mm M1) (f s) gg (E s) ok u = sh r D.k0 D.b0 (D.lst N1 M1 s u)) ∧
      MovFam (D.n N1) (PT4.Arith.mm M1) f gg E ok x A.hh ∧ (∀ s, Mb d A W Δ B q (g s) (D.n N1) (PT4.Arith.mm M1) a0 c0 (f s) gg (E s) ok) ∧ (OneLat fun s => XX d A q (g s) (D.n N1) (PT4.Arith.mm M1) (f s) gg (E s) ok) ∧
      (∀ u, (∀ a, Reg Es Hs fun s => (XX d A q (g s) (D.n N1) (PT4.Arith.mm M1) (f s) gg (E s) ok u).1 a) ∧ ∀ j, Reg Es Hs fun s => (XX d A q (g s) (D.n N1) (PT4.Arith.mm M1) (f s) gg (E s) ok u).2 j) ∧
      ∀ (y : Basic Es Hs) (Ψ : F5 ≃ₗ[ℝ] F5) (k : ZMod (D.n N1) ⊕ ZMod (PT4.Arith.mm M1) ⊕ D.Cp N1 M1 → ℝ) (w : ZMod (D.n N1) ⊕ ZMod (PT4.Arith.mm M1) ⊕ D.Cp N1 M1 → F5), (∀ v, 0 < k v ∧ w v = k v • Ψ (PT4.Cls.gvec (D.n N1) (PT4.Arith.mm M1) (f y) gg (E y) v)) → ∀ l : F5, (∀ v, 0 < l ⬝ᵥ PT4.Cls.gvec (D.n N1) (PT4.Arith.mm M1) (f y) gg (E y) v) →
        ∀ L : Subfield ℝ, (∀ v a, w v a ∈ L) → ∀ i, y.1 i ∈ L := by
  classical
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
  have inj : ∀ s a a', x s a = x s a' → a = a' := fun s a a' h => by
    have e : ∀ a, x s a = cval d A (dg d q (g s)) (A.e (A.e.symm (.inr a))) := fun a => by rw [Equiv.apply_symm_apply]; rfl
    rw [e, e] at h
    exact Sum.inr_injective (A.e.symm.injective ((P.mono _ (hD s)).injective h))
  obtain ⟨Λ, ι, _, _, pl, ξ, Cr, k0, b0, L, ⟨n1, n2, n3, n4, n5⟩, neΛ, edge, win, rX, rC, fld0, base⟩ := PT4.Fdm.Big.baseP Es Hs hne x (fun a => mcol_reg sq A.ka A.ρ (dr a.1) a.1 a.2.1 (fun s => r9 s a.1 a.2.1) a.2.2) (fun a => d.u a.1) (fun s a => ⟨(xb s a).1, by have := (xb s a).2; linarith⟩) (fun a => d12 a.1) ord inj A.hh
    (fun s a => (xh s a).trans (by linarith)) A.hh
  let U : Basic Es Hs → Kp r J ⊕ C → FF r := fun s u => (sh r k0 b0).symm (wL d A (dg d q (g s)) (g s) u)
  let D : Shape r (Basic Es Hs) (Kp r J ⊕ C) := { k0 := k0, b0 := b0, H' := A0.hh, L := L, Λ := Λ, ι := ι, pl := pl, ξ := ξ, C := Cr, U := U, lk := fun p => .inl (.inr p) }
  have eH : D.H = A.hh := ehh.symm
  have Dok : D.Ok := by
    refine ⟨neΛ, by rw [eH]; exact n1, by rw [eH]; exact n2, by rw [eH]; exact ⟨n3, n4, n5⟩, fun N1 M1 h1 h2 => (base N1 M1 h1 h2).1, fun y i u z hz' => win y i u z (by rw [eH] at hz'; exact hz'), edge, fun y p => ?_, fun p p' h => Sum.inr_injective (Sum.inl_injective h), fun y u hu p q' τ hp hq' hτ hle => ?_⟩
    · show (sh r k0 b0).symm (lnk (A.M p) p.1) = _
      rw [sh_lk]; congr 1
      rw [eM]; show (k0 : ℝ) + _ = ((k0 + A0.hh + 10 * jn p : ℕ) : ℝ); push_cast; ring
    · have hle : pnt p q' τ ((sh r k0 b0).symm (wL d A (dg d q (g y)) (g y) u)) ≤ 0 := hle
      rw [pnt_sh] at hle
      have e : wL d A (dg d q (g y)) (g y) u = wL d A0 (dg d q (g y)) (g y) u := by
        rcases u with (a | a) | c
        · show ycap d A.ka A.ρ _ _ _ = ycap d A0.ka A0.ρ _ _ _; rw [eka, eρ]
        · exact absurd rfl (hu a)
        · rfl
      rw [e] at hle
      have := place P0 (hD y) Pn.s01 (bd y) (p := mv 1 (-(k0 : ℝ)) p) (q := mv 1 (-(b0 : ℝ)) q') (by simp only [mv]; nlinarith) (by simp only [mv]; nlinarith) hτ _ hle
      simp only [mv] at this
      constructor <;> [have := this.1; have := this.2] <;> show _ < (A0.hh : ℝ) ^ 2 <;> show _ - 2 * (_ : ℝ) * _ + _ < _ <;> linarith
  refine ⟨D, Dok, fun N1 M1 hN1 hM1 => ?_⟩
  obtain ⟨K, ok, M⟩ := base N1 M1 hN1 hM1
  let n : ℕ := D.n N1
  let m : ℕ := PT4.Arith.mm M1
  let κ : Type := D.Cp N1 M1
  let f : Basic Es Hs → ℕ → ℝ := fun y t => 1 * PT4.Arith.col N1 (XF (ξ y)) t + -(k0 : ℝ)
  let gg : ℕ → ℝ := fun c => (c : ℝ) + -(b0 : ℝ)
  let E : Basic Es Hs → κ → Ell := fun y k => Etr 1 (-(k0 : ℝ)) (-(b0 : ℝ)) (PT4.Cls.EE N1 M1 (Fintype.card Λ) (XF (ξ y)) (Cr y) k)
  have M : MovFam n m f gg E ok x A.hh := M
  have qk : ∀ a : ℕ, IsRat (-(a : ℝ)) := fun a => ⟨-(a : ℚ), by push_cast; rfl⟩
  have ratg : ∀ c, IsRat (gg c) := fun c => ⟨(c : ℚ) + -(b0 : ℚ), by show (c : ℝ) + -(b0 : ℝ) = _; push_cast; rfl⟩
  have rat1 : IsRat 1 := ⟨1, by simp⟩
  have colr : ∀ t < n, Reg Es Hs fun y => PT4.Arith.col N1 (XF (ξ y)) t := fun t ht => PT4.Fm.col_R K.nm (fun y => y) (PT4.Fm.alg_fp Es Hs) rX ht
  have regf : ∀ t < n, Reg Es Hs fun y => f y t := fun t ht => ((PT4.Fm.reg_rat rat1).mul (colr t ht)).add (PT4.Fm.reg_rat (qk k0))
  have regE : ∀ k m, Reg Es Hs fun y => (E y k).vec m := fun k m => by
    have c := fun m => PT4.Fm.EE_R (M1 := M1) K.nm.good K.nm.card (PT4.Fm.alg_fp Es Hs) colr rC k m
    show Reg Es Hs fun y => (Etr 1 (-(k0 : ℝ)) (-(b0 : ℝ)) (PT4.Cls.EE N1 M1 (Fintype.card Λ) (XF (ξ y)) (Cr y) k)).vec m
    simp only [PT4.Fb.Etr_vec _ _ (_root_.one_pos : (0 : ℝ) < 1)]
    exact PT4.Fm.th_R _root_.one_pos ⟨rat1, qk k0, qk b0⟩ c m
  have fld : ∀ (y : Basic Es Hs) (Ψ : F5 ≃ₗ[ℝ] F5) (k : ZMod n ⊕ ZMod m ⊕ κ → ℝ) (w : ZMod n ⊕ ZMod m ⊕ κ → F5), (∀ v, 0 < k v ∧ w v = k v • Ψ (PT4.Cls.gvec n m (f y) gg (E y) v)) → ∀ l : F5, (∀ v, 0 < l ⬝ᵥ PT4.Cls.gvec n m (f y) gg (E y) v) →
        ∀ L : Subfield ℝ, (∀ v a, w v a ∈ L) → ∀ i, y.1 i ∈ L := by
    intro y Ψ k w hw l hl L hL
    have hf := gvec_sh n m k0 b0 (PT4.Arith.col N1 (XF (ξ y))) (fun k => (k : ℝ)) (PT4.Cls.EE N1 M1 (Fintype.card Λ) (XF (ξ y)) (Cr y))
    refine fld0 y L fun a => PT4.Fm.gv_down (C := Cr y) (K.nm.good y) (K.nm.card y) ((th (-(k0 : ℝ)) (-(b0 : ℝ)) _root_.one_pos).trans Ψ) (w := w) (k := k)
      (fun v => ⟨(hw v).1, by rw [(hw v).2, hf v]; rfl⟩) (l := PT4.Fk.dv ((PT4.Fk.vd l).comp (th (-(k0 : ℝ)) (-(b0 : ℝ)) _root_.one_pos).toLinearMap))
      (fun v => by
        have := hl v
        rw [hf v] at this
        rw [PT4.Fk.dv_dot]; exact this) L hL _ (PT4.Per.mem_XF.2 ⟨a, rfl⟩)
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
  refine ⟨f, gg, E, ok, t0, r0, x, fun s u => ?_, M, fun s => ⟨P, Pn, hD s, bd s, pin s, em s, M.good s, M.dist s, M.av s⟩, ?_, fun u => gb_reg (by omega) (by omega) regf (fun t _ => ratg t) regE (fun l => wL_reg sq am as dr l) u, fld⟩
  · have hf := gvec_sh n m k0 b0 (PT4.Arith.col N1 (XF (ξ s))) (fun k => (k : ℝ)) (PT4.Cls.EE N1 M1 (Fintype.card Λ) (XF (ξ s)) (Cr s))
    rcases u with t | c | k | j | j | l
    · exact Prod.ext (hf (.inl t)) rfl
    · exact Prod.ext (hf (.inr (.inl c))) rfl
    · exact Prod.ext (hf (.inr (.inr k))) rfl
    · exact Prod.ext (map_zero (th (-(k0 : ℝ)) (-(b0 : ℝ)) _root_.one_pos)).symm rfl
    · exact Prod.ext (sh_one (r := r) k0 b0).symm rfl
    · exact ((sh r (k0 : ℝ) b0).apply_symm_apply _).symm
  refine whole (Basic Es Hs) (J × Fin (r + 2) × Fin 6) κ (Kp r J ⊕ C) n m f gg E ok x A.hh M A.hh H0 hh3 t0 nb r0 (2 * A.hh + 1) Bx r (fun s => wL d A (dg d q (g s)) (g s)) ?_ ?_
  · intro s p q' τ hp hq _ hτ a ha
    exact place P (hD s) Pn.s01 (bd s) (PT4.Fk.pg_sq (finc s) (by omega) hp) (PT4.Fk.pg_sq ginc (by omega) hq) hτ a ha
  · intro s s' φ hφ
    have e : ∀ s, wlist f gg t0 nb r0 (2 * A.hh + 1) (fun s => wL d A (dg d q (g s)) (g s)) s = wl d q A (g s) := fun s => gbase_congr (by omega) (by omega) (colE s) rowE _ _
    rw [e] at hφ ⊢
    simp only [e]
    exact (lat s s').1 φ hφ

end

end PT4.Fdm.W.Big
