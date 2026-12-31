/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.OneHost
public import Library.SymmetryExactAnyDim.HostFacts
public import Library.FacetFamilyDim.Base
public import Library.FacetFamilyNameless.Wide
public import Library.FacetFamilyNameless.Sym

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The base with a moving window that is wide against its rows, its caps and a given number of further names.
The width: `family_hostRb`.
Clause (e) and the Corollary, Theorem B and Theorem C of these texts are not in this unit.

Notes on the statements. S is any non-empty basic set. No cited theorem.

=== STATEMENTS
* Wide : The base with a moving window that is wide against its rows, its caps and a given number of further names.
-/

/-! # Symmetry exact any dim: wide base

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module Matrix PT4.Arith PT4.Per PT4.Ari

open PT4.Cls (VV EE gvec okc okc_same Same Grid Inc1)

open PT4.Dim (Base F5)

open PT4.Dim.K (GoodK bv)

open PT4.Fb (Host Etr Etr_F Etr_vec th bx)

open PT4.Fp (Reg)

open PT4.Fm (IsRat)

namespace PT4.Syd.Wd

open PT4.Dm PT4.Fdm

/-- the base is wide against its rows, its caps and Bd further names -/
structure Wide {S κ : Type} (Bd n m : ℕ) (f : S → ℕ → ℝ) (g : ℕ → ℝ) (E : S → κ → Ell) (ok : ZMod n → ZMod m → Prop) (N1 M1 c : ℕ) (ι0 : Type) (X : S → Finset ℝ) (C : S → ι0 → Ell) (β : VV ι0 N1 M1 c ≃ ZMod n ⊕ ZMod m ⊕ κ) (a δ1 δ2 : ℝ) (ha : 0 < a) : Prop where
  neq : n = N1 + c + 100 + 1
  col : ∀ t, ∃ t', β (.inl t) = .inl t'
  wk : ∀ s, PT4.Ng.Wk N1 (X s) (C s)
  card : ∀ s, (X s).card = c
  c0 : 0 < c
  left : ∀ s, ∀ x ∈ X s, 2 * x < (N1 : ℝ) + 100
  M86 : 86 ≤ M1
  big : 3 * (9 * (M1 + 101) + (Nat.card ι0 + Bd) + 5 * (4 * c + 2) + 3) + 1000 ≤ N1
  vec : ∀ s v, ∃ k : ℝ, 0 < k ∧ gvec n m (f s) g (E s) (β v) = k • th δ1 δ2 ha (PT4.Cls.gv N1 M1 c (X s) (C s) v)
  last : ∀ q : ℕ, q ≤ M1 + 100 → ∃ t r, ok t r ∧ (∀ s, f s t.val = a * ((N1 : ℝ) + 100) + δ1) ∧ g r.val = q + δ2
  two : ∀ j : ℕ, j ≤ 1 → ∀ q : ℕ, (q = 0 ∨ q = M1 + 100) → ∃ t r, ok t r ∧ (∀ s, f s t.val = a * ((N1 : ℝ) + j) + δ1) ∧ g r.val = q + δ2
  top : ∃ r, ∀ t, ok t r
  inj : ∀ s s', X s = X s' → s = s'

/-- `FamilyBaseR` of PT4FdmBase with a base that is wide against its rows, its caps and Bd further names (clause `Wide`) -/
def FamilyBaseW : Prop :=
  ∀ (s : Type) [Fintype s] (E0 H0 : Finset (MvPolynomial s ℚ)), (Basic E0 H0).Nonempty → ∀ (α : Type) [Finite α] (x : Basic E0 H0 → α → ℝ), (∀ a, Reg E0 H0 fun y => x y a) →
    ∀ z : α → ℤ, (∀ y a, (z a : ℝ) < x y a ∧ x y a < z a + 1) → (∀ y y' a a', x y a ≤ x y a' → x y' a ≤ x y' a') → ∀ q N Bd : ℕ, (∀ y a, |x y a| < 2 * q + 3) →
      ∃ (n m : ℕ) (κ : Type) (_ : Finite κ) (f : Basic E0 H0 → ℕ → ℝ) (g : ℕ → ℝ) (E : Basic E0 H0 → κ → Ell) (ok : ZMod n → ZMod m → Prop), N < n ∧ (∃ (N1 M1 c : ℕ) (ι0 : Type) (_ : Finite ι0) (X : Basic E0 H0 → Finset ℝ) (C : Basic E0 H0 → ι0 → Ell) (β : VV ι0 N1 M1 c ≃ ZMod n ⊕ ZMod m ⊕ κ) (a δ1 δ2 : ℝ) (ha : 0 < a), Wide Bd n m f g E ok N1 M1 c ι0 X C β a δ1 δ2 ha) ∧ MovFam n m f g E ok x q ∧ (∀ c, IsRat (g c)) ∧
        (∀ t < n, Reg E0 H0 fun y => f y t) ∧ (∀ k m, Reg E0 H0 fun y => (E y k).vec m) ∧
        ∀ (y : Basic E0 H0) (Ψ : F5 ≃ₗ[ℝ] F5) (k : ZMod n ⊕ ZMod m ⊕ κ → ℝ) (w : ZMod n ⊕ ZMod m ⊕ κ → F5), (∀ v, 0 < k v ∧ w v = k v • Ψ (gvec n m (f y) g (E y) v)) → ∀ l : F5, (∀ v, 0 < l ⬝ᵥ gvec n m (f y) g (E y) v) →
          ∀ L : Subfield ℝ, (∀ v a, w v a ∈ L) → ∀ i, y.1 i ∈ L

/-- PART 7 -/
theorem familyBaseW : FamilyBaseW := by
  classical
  intro s _ E0 H0 hne α _ x hr z hz hord q N Bd hq
  obtain ⟨y00, hy00⟩ := hne
  let y0 : Basic E0 H0 := ⟨y00, hy00⟩
  let R : ℕ := (2 * q + 3) ^ 2
  have R9 : 9 ≤ R := by
    have := Nat.pow_le_pow_left (show 3 ≤ 2 * q + 3 by omega) 2
    exact this
  have Rq : 2 * q + 3 ≤ R := by show 2 * q + 3 ≤ (2 * q + 3) ^ 2; nlinarith
  have Rr : (R : ℝ) = (2 * q + 3) ^ 2 := by show (((2 * q + 3) ^ 2 : ℕ) : ℝ) = _; push_cast; ring
  have Rq' : (2 * q + 3 : ℝ) ≤ R := by exact_mod_cast Rq
  have R9' : (9 : ℝ) ≤ R := by exact_mod_cast R9
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  -- the joined functions
  let ι := {j : ℤ // j ∈ Finset.Icc (-(R : ℤ)) R} ⊕ α
  let w : Basic E0 H0 → ι → ℝ := fun y => Sum.elim (fun j => (j.1 : ℝ)) (x y)
  have le1 : ∀ y a (j : ℤ), (j : ℝ) ≤ x y a ↔ j ≤ z a := fun y a j => by
    constructor
    · intro h
      have : (j : ℝ) < ((z a + 1 : ℤ) : ℝ) := by push_cast; exact h.trans_lt (hz y a).2
      have : j < z a + 1 := by exact_mod_cast this
      omega
    · intro h
      have : (j : ℝ) ≤ z a := by exact_mod_cast h
      exact this.trans (hz y a).1.le
  have le2 : ∀ y a (j : ℤ), x y a ≤ (j : ℝ) ↔ z a + 1 ≤ j := fun y a j => by
    constructor
    · intro h
      have : (z a : ℝ) < j := (hz y a).1.trans_le h
      have : z a < j := by exact_mod_cast this
      omega
    · intro h
      have : ((z a + 1 : ℤ) : ℝ) ≤ j := by exact_mod_cast h
      push_cast at this
      exact (hz y a).2.le.trans this
  have hw : ∀ y y' i i', w y i ≤ w y i' → w y' i ≤ w y' i' := by
    rintro y y' (j | a) (j' | a') h
    · exact h
    · exact (le1 y' a' j.1).2 ((le1 y a' j.1).1 h)
    · exact (le2 y' a j'.1).2 ((le2 y a j'.1).1 h)
    · exact hord y y' a a' h
  obtain ⟨n', c, cm, cs⟩ := sortc y0 w hw
  let X : Basic E0 H0 → Fin n' → ℝ := fun y j => w y (c j)
  have int0 : ∀ j : ℤ, |j| ≤ R → ∃ i, ∀ y, X y i = j := fun j hj => by
    obtain ⟨i, hi⟩ := cs (.inl ⟨j, Finset.mem_Icc.2 (abs_le.1 hj)⟩)
    exact ⟨i, fun y => (hi y).symm⟩
  have wb : ∀ y i, |w y i| ≤ R := by
    rintro y (j | a)
    · have := abs_le.2 (Finset.mem_Icc.1 j.2)
      have : ((|j.1| : ℤ) : ℝ) ≤ ((R : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at this; exact this
    · exact (hq y a).le.trans Rq'
  let a : ℚ := -((R : ℚ) + 1)
  let b : ℚ := (R : ℚ) + 1
  have ha : (a : ℝ) = -((R : ℝ) + 1) := by simp only [a]; push_cast; ring
  have hb : (b : ℝ) = (R : ℝ) + 1 := by simp only [b]; push_cast; ring
  have Xb : ∀ y j, (a : ℝ) < X y j ∧ X y j < b := fun y j => by
    have := abs_le.1 (wb y (c j))
    rw [ha, hb]; constructor <;> linarith [this.1, this.2]
  have Xr : ∀ j, Reg E0 H0 fun y => X y j := fun j => by
    show Reg E0 H0 fun y => w y (c j)
    rcases c j with i | i
    · have := Reg.const (E := E0) (H := H0) ((i.1 : ℤ) : ℚ)
      simp only [Rat.cast_intCast] at this
      exact this
    · exact hr i
  -- the signs of the ghost cap
  have sg : ∀ y y' j (r : ℤ), (X y j ^ 2 + (r : ℝ) ^ 2 < (R : ℝ) ^ 2 ↔ X y' j ^ 2 + (r : ℝ) ^ 2 < (R : ℝ) ^ 2) ∧ (X y j ^ 2 + (r : ℝ) ^ 2 = (R : ℝ) ^ 2 ↔ X y' j ^ 2 + (r : ℝ) ^ 2 = (R : ℝ) ^ 2) := by
    intro y y' j r
    show (w y (c j) ^ 2 + _ < _ ↔ w y' (c j) ^ 2 + _ < _) ∧ (w y (c j) ^ 2 + _ = _ ↔ w y' (c j) ^ 2 + _ = _)
    rcases c j with i | i
    · exact ⟨Iff.rfl, Iff.rfl⟩
    · show (x y i ^ 2 + _ < _ ↔ x y' i ^ 2 + _ < _) ∧ (x y i ^ 2 + _ = _ ↔ x y' i ^ 2 + _ = _)
      by_cases hr' : |r| < R
      · have k1 : (|(r : ℝ)|) ≤ R - 1 := by
          have : |r| ≤ (R : ℤ) - 1 := by omega
          exact_mod_cast this
        have k2 : (r : ℝ) ^ 2 ≤ ((R : ℝ) - 1) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) k1 2
        have k3 : ∀ y, x y i ^ 2 + (r : ℝ) ^ 2 < (R : ℝ) ^ 2 := fun y => by
          have : x y i ^ 2 < (2 * q + 3) ^ 2 := by rw [← sq_abs]; exact pow_lt_pow_left₀ (hq y i) (abs_nonneg _) two_ne_zero
          rw [← Rr] at this
          nlinarith
        exact ⟨iff_of_true (k3 y) (k3 y'), iff_of_false (k3 y).ne (k3 y').ne⟩
      · have k1 : (R : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast not_lt.1 hr'
        have k2 : (R : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := by rw [← sq_abs (r : ℝ)]; exact pow_le_pow_left₀ (by positivity) k1 2
        have k3 : ∀ y, (R : ℝ) ^ 2 < x y i ^ 2 + (r : ℝ) ^ 2 := fun y => by
          have : x y i ≠ 0 := fun h => by
            have u1 := (le1 y i 0).1 (by rw [h]; simp)
            have u2 := (le2 y i 0).1 (by rw [h]; simp)
            omega
          have : 0 < x y i ^ 2 := by positivity
          linarith
        exact ⟨iff_of_false (k3 y).not_gt (k3 y').not_gt, iff_of_false (k3 y).ne' (k3 y').ne'⟩
  have hW := ghost_win R (by omega) ha hb X cm Xb (by obtain ⟨j, h⟩ := int0 R (by simp); exact ⟨j, fun y => by rw [h]; push_cast; rfl⟩)
    (by obtain ⟨j, h⟩ := int0 (-R) (by simp); exact ⟨j, fun y => by rw [h]; push_cast; rfl⟩) (by obtain ⟨j, h⟩ := int0 0 (by simp); exact ⟨j, fun y => by rw [h]; push_cast; rfl⟩) sg
  -- the host
  obtain ⟨S', g, Λ, ι0, fΛ, fι, N1, M1, t0, r0, pl, ξ, C, al, d, δ, gb, al0, rat3, fld, regc, hN, ⟨cpos, M86, left, big⟩, hδ, H⟩ := PT4.Fw.family_hostRb E0 H0 ⟨y00, hy00⟩ a b X Xr cm Xb a ⟨a, rfl⟩ hW N Bd
  let e : Basic E0 H0 ≃ S' := (Equiv.ofBijective g gb).symm
  have ge : ∀ y, g (e y) = y := fun y => (Equiv.ofBijective g gb).apply_symm_apply y
  have al' : 0 < al⁻¹ := inv_pos.2 al0
  have P0 := ((Host_pre H (e y0)).tr al' (-(al⁻¹ * d)) (-δ)).comap e
  have t1 := H.t1; have t2 := H.t2; have r1 := H.r1; have r2 := H.r2
  have mbig : M1 < mm M1 := by simp only [mm]; omega
  refine ⟨N1 + Fintype.card Λ + 100 + 1, mm M1, ι0 ⊕ {d : Ix0 // d.Ok N1 M1 (Fintype.card Λ)}, inferInstance, fun y t => al⁻¹ * col N1 (XF (ξ (e y))) t + -(al⁻¹ * d), fun r => (r : ℝ) + -δ,
    fun y k => Etr al⁻¹ (-(al⁻¹ * d)) (-δ) (EE N1 M1 (Fintype.card Λ) (XF (ξ (e y))) (C (e y)) k), okc N1 M1 (Fintype.card Λ) (XF (ξ (e y0))) (Sum.elim (C (e y0)) fun _ : Unit => Etr al d δ (ghost R)), by omega, ?wide, ?_, fun r => by obtain ⟨t, ht⟩ := rat3.2.2; exact ⟨r + -t, by rw [ht]; push_cast; rfl⟩, ?_, ?_, ?_⟩
  case wide =>
    have hc := fun y => H.K.nm.card (e y)
    have hg := fun y => H.K.nm.good (e y)
    have vt : ∀ t, t < N1 + Fintype.card Λ + 100 + 1 → ((t : ZMod (N1 + Fintype.card Λ + 100 + 1))).val = t := fun t ht => ZMod.val_cast_of_lt ht
    have vr : ∀ r : ℕ, r ≤ M1 + 100 → ((r : ZMod (mm M1))).val = r := fun r hr => ZMod.val_cast_of_lt (by simp only [mm]; omega)
    have cb : ∀ y (j : ℕ), j ≤ 100 → col N1 (XF (ξ (e y))) (N1 + Fintype.card Λ + j) = N1 + j := fun y j hj => by rw [← hc y]; exact col_big (hg y) j hj
    refine ⟨N1, M1, Fintype.card Λ, ι0, inferInstance, fun y => XF (ξ (e y)), fun y => C (e y), Equiv.refl _, al⁻¹, -(al⁻¹ * d), -δ, al', ?_⟩
    refine { neq := rfl, col := fun t => ⟨t, rfl⟩, wk := fun y => ⟨hg y, fun i => ((H.sysJ (e y)).ell (.inl i)).2⟩, card := hc, c0 := cpos, left := fun y => left (e y), M86 := M86, big := big, vec := fun y v => ?_, last := fun q hq => ?_, two := fun j hj q hq => ?_, top := ?_, inj := fun y y' q => ?_ }
    · obtain ⟨fc, f0, hf⟩ := gvec_tr (N1 + Fintype.card Λ + 100 + 1) (mm M1) al' (-(al⁻¹ * d)) (-δ) (col N1 (XF (ξ (e y)))) (fun k => (k : ℝ)) (EE N1 M1 (Fintype.card Λ) (XF (ξ (e y))) (C (e y)))
      exact ⟨fc v, f0 v, hf v⟩
    · refine ⟨((N1 + Fintype.card Λ + 100 : ℕ) : ZMod _), (q : ZMod (mm M1)), PT4.Fw.okB (H.sysJ (e y0)) (hc y0) (by omega) hq (Or.inr ⟨by omega, Or.inl rfl⟩), fun y => ?_, ?_⟩
      · show al⁻¹ * col N1 (XF (ξ (e y))) _ + _ = _
        rw [vt _ (by omega), cb y 100 le_rfl]; push_cast; ring
      · show ((_ : ℕ) : ℝ) + _ = _
        rw [vr q hq]
    · refine ⟨((N1 + Fintype.card Λ + j : ℕ) : ZMod _), (q : ZMod (mm M1)), PT4.Fw.okB (H.sysJ (e y0)) (hc y0) (by omega) (by omega) (hq.elim (fun h => Or.inr ⟨by omega, Or.inr h⟩) Or.inl), fun y => ?_, ?_⟩
      · show al⁻¹ * col N1 (XF (ξ (e y))) _ + _ = _
        rw [vt _ (by omega), cb y j (by omega)]
      · show ((_ : ℕ) : ℝ) + _ = _
        rw [vr q (by omega)]
    · refine ⟨((M1 + 100 : ℕ) : ZMod (mm M1)), fun t => ?_⟩
      have := PT4.Fw.okB (H.sysJ (e y0)) (hc y0) (t := t.val) (ZMod.val_lt t) (r := M1 + 100) le_rfl (Or.inl rfl)
      rwa [ZMod.natCast_zmod_val] at this
    · by_contra ne
      obtain ⟨t, -, h⟩ := H.dist (y := e y) (y' := e y') fun k => ne (e.injective k)
      exact h (by rw [show XF (ξ (e y)) = XF (ξ (e y')) from q])
  rotate_left
  · -- the columns are regular
    intro t ht
    obtain ⟨rX, -⟩ := regc e ge
    have c := PT4.Fm.col_R H.K.nm e (PT4.Fm.alg_fp E0 H0) rX ht
    exact ((PT4.Fm.reg_rat rat3.1.inv).mul c).add (PT4.Fm.reg_rat (rat3.1.inv.mul rat3.2.1).neg)
  · -- the caps are regular
    intro k m
    obtain ⟨rX, rC⟩ := regc e ge
    have c := fun m => PT4.Fm.EE_R (fun y => H.K.nm.good (e y)) (fun y => H.K.nm.card (e y)) (PT4.Fm.alg_fp E0 H0) (fun t ht => PT4.Fm.col_R H.K.nm e (PT4.Fm.alg_fp E0 H0) rX ht) rC k m
    simp only [Etr_vec _ _ al']
    exact PT4.Fm.th_R al' ⟨rat3.1.inv, (rat3.1.inv.mul rat3.2.1).neg, rat3.2.2.neg⟩ c m
  · -- the fields
    intro y Ψ k w hw l hl L hL
    obtain ⟨fc, f0, hf⟩ := gvec_tr (N1 + Fintype.card Λ + 100 + 1) (mm M1) al' (-(al⁻¹ * d)) (-δ) (col N1 (XF (ξ (e y)))) (fun k => (k : ℝ)) (EE N1 M1 (Fintype.card Λ) (XF (ξ (e y))) (C (e y)))
    have := (fld (e y) L).1 fun a => PT4.Fm.gv_down (C := C (e y)) (H.K.nm.good (e y)) (H.K.nm.card (e y)) ((th (-(al⁻¹ * d)) (-δ) al').trans Ψ) (w := w) (k := fun v => k v * fc v)
      (fun v => ⟨mul_pos (hw v).1 (f0 v), by rw [(hw v).2, hf v, map_smul, smul_smul]; rfl⟩) (l := PT4.Fk.dv ((PT4.Fk.vd l).comp (th (-(al⁻¹ * d)) (-δ) al').toLinearMap))
      (fun v => by
        have := hl v
        rw [hf v, dotProduct_smul, smul_eq_mul] at this
        rw [PT4.Fk.dv_dot]; exact pos_of_mul_pos_right this (f0 v).le) L hL _ (mem_XF.2 ⟨a, rfl⟩)
    rw [ge] at this; exact this
  -- the columns and rows of the window
  have fw : ∀ y t, t < n' + 2 → al⁻¹ * col N1 (XF (ξ (e y))) (t0 + t) + -(al⁻¹ * d) = bx a b (X y) t := fun y t ht => by
    rw [H.ef (e y) t ht, ge]; field_simp; ring
  have gw : ∀ r : ℕ, ((r0 + r : ℕ) : ℝ) + -δ = a + r := fun r => by rw [← hδ]; ring
  have aq : (a : ℝ) < -(2 * q + 3) := by rw [ha]; linarith
  have bq : (2 * q + 3 : ℝ) < b := by rw [hb]; linarith
  have inc := fun y => (P0.grid y).hf
  have incg := (P0.grid y0).hg
  have b0 : ∀ y, al⁻¹ * col N1 (XF (ξ (e y))) t0 + -(al⁻¹ * d) = a := fun y => fw y 0 (by omega)
  have bl : ∀ y, al⁻¹ * col N1 (XF (ξ (e y))) (t0 + (n' + 2 - 1)) + -(al⁻¹ * d) = b := fun y => (fw y (n' + 1) (by omega)).trans (bx_last _ _ _)
  have g0 : (r0 : ℝ) + -δ = a := by have := gw 0; push_cast at this; simpa using this
  have gl : ((r0 + (2 * R + 3 - 1) : ℕ) : ℝ) + -δ = b := by rw [gw, ha, hb, show 2 * R + 3 - 1 = 2 * R + 2 by omega]; push_cast; ring
  have winc : ∀ y t, t < N1 + Fintype.card Λ + 100 + 1 → |al⁻¹ * col N1 (XF (ξ (e y))) t + -(al⁻¹ * d)| ≤ 2 * q + 3 → ∃ i, i < n' + 2 ∧ t = t0 + i := fun y t ht h => by
    obtain ⟨h1, h2⟩ := abs_le.1 h
    exact in_win (inc y) (nb := n' + 2) (by omega) (by omega) ht ((b0 y).trans_le (by linarith)) (le_trans (by linarith) (bl y).ge)
  have winr : ∀ r, r < mm M1 → |(r : ℝ) + -δ| ≤ 2 * q + 3 → ∃ i, i < 2 * R + 3 ∧ r = r0 + i := fun r hr h => by
    obtain ⟨h1, h2⟩ := abs_le.1 h
    exact in_win incg (nb := 2 * R + 3) (by omega) (by omega) hr (g0.trans_le (by linarith)) (le_trans (by linarith) gl.ge)
  refine { grid := P0.grid, same := P0.same, good := P0.good, dist := P0.dist, rig := P0.rig, ne := P0.ne, av := fun y t r o => ?_, caps := fun y k t r ht hr h1 h2 => ?_, int := fun j hj => ?_, mov := fun i => ?_,
           row := fun j hj => ?_, onlyc := fun y t ht h => ?_, onlyr := fun r hr h => ?_, bdc := fun y => ?_, bdr := ?_ }
  · -- no valid cell near (0,0)
    by_contra k
    push Not at k
    obtain ⟨k1, k2⟩ := k
    obtain ⟨i, hi, ei⟩ := winc y _ (ZMod.val_lt t) (k1.trans (by linarith))
    obtain ⟨j, hj, ej⟩ := winr _ (ZMod.val_lt r) (k2.trans (by linarith))
    have o' := (okc_same (H.sameJ (e y0) (e y)) t r).1 o (.inl (.inr ()))
    have o' : 0 ≤ (Etr al d δ (ghost R)).F (col N1 (XF (ξ (e y))) t.val) (r.val : ℝ) := o'
    have e1 : col N1 (XF (ξ (e y))) t.val = al * (al⁻¹ * col N1 (XF (ξ (e y))) t.val + -(al⁻¹ * d)) + d := by field_simp; ring
    have e2 : (r.val : ℝ) = ((r.val : ℝ) + -δ) + δ := by ring
    rw [e1, e2, Etr_F d δ al0, ghost_F] at o'
    have v1 := pow_le_pow_left₀ (abs_nonneg _) k1 2
    have v2 := pow_le_pow_left₀ (abs_nonneg _) k2 2
    rw [sq_abs] at v1 v2
    have : 2 * (q : ℝ) ^ 2 < (R : ℝ) ^ 2 := by nlinarith
    linarith
  · obtain ⟨i, hi, rfl⟩ := winc y t ht h1
    obtain ⟨j, hj, rfl⟩ := winr r hr h2
    have := H.freeE (e y) k i j hi hj
    rw [← H.ef (e y) i hi] at this
    show 0 < (Etr al⁻¹ (-(al⁻¹ * d)) (-δ) _).F _ _
    rw [Etr_F _ _ al']; exact this
  · have hj' : |j| ≤ (R : ℤ) := by omega
    obtain ⟨i, hi⟩ := int0 j hj'
    exact ⟨t0 + (i.val + 1), by omega, fun y => (fw y _ (by omega)).trans ((bx_mid _ _ _ i).trans (hi y))⟩
  · obtain ⟨i, hi⟩ := cs (.inr i)
    exact ⟨t0 + (i.val + 1), by omega, fun y => (fw y _ (by omega)).trans ((bx_mid _ _ _ i).trans (hi y).symm)⟩
  · have hj' := abs_le.1 hj
    refine ⟨r0 + (j + (R + 1)).toNat, by omega, (gw _).trans ?_⟩
    have : (((j + (R + 1)).toNat : ℤ) : ℝ) = ((j + (R + 1) : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
    push_cast at this
    rw [this, ha]; ring
  · obtain ⟨i, hi, rfl⟩ := winc y t ht h
    rcases bx_cases hi with rfl | ⟨i, rfl⟩ | rfl
    · have := b0 y
      rw [Nat.add_zero, this, abs_le] at h; linarith [h.1]
    · have v : ∀ y', al⁻¹ * col N1 (XF (ξ (e y'))) (t0 + (i.val + 1)) + -(al⁻¹ * d) = w y' (c i) := fun y' => (fw y' _ hi).trans (bx_mid _ _ _ i)
      rcases hc : c i with j | j
      · exact .inl ⟨j.1, fun y' => (v y').trans (by rw [hc]; rfl)⟩
      · exact .inr ⟨j, fun y' => (v y').trans (by rw [hc]; rfl)⟩
    · have := (fw y (n' + 1) (by omega)).trans (bx_last _ _ _)
      rw [this, abs_le] at h; linarith [h.2]
  · obtain ⟨i, hi, rfl⟩ := winr r hr h
    exact ⟨(i : ℤ) - (R + 1), (gw i).trans (by rw [ha]; push_cast; ring)⟩
  · constructor
    · exact lt_trans (lt_of_lt_of_eq (inc y 0 t0 t1 (by omega)) (b0 y)) aq
    · exact lt_trans bq (lt_of_eq_of_lt (bl y).symm (inc y _ _ (by omega) (by omega)))
  · constructor
    · exact lt_trans (lt_of_lt_of_eq (incg 0 r0 r1 (by omega)) g0) aq
    · exact lt_trans bq (lt_of_eq_of_lt gl.symm (incg _ _ (by omega) (by omega)))

end PT4.Syd.Wd
