/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.Frame
public import Library.SymmetryExactAnyDim.Glue
public import Library.FacetFamilyDim.FromHost

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

One host for each orbit of corners, carried round by the group.
One good star (h0, p0) for all corners. In the frame M y = (H_(v 0) y, .., H_(v D) y, ep s y) the cap at v is h0 and the cuts are p0 minus ep ka sl times a constant form. First choose ep, then ka so small that the family is in the box of the good star. The host at the corner (1,q) for the state y is x_q(y). At (a,q) put T a x_q(a^(-1) y): the forms of the core at (a,q) for y are the images of those at (1,q) for a^(-1) y (`FS_sh`).

Notes on the statements. All constants are functions of the class `Reg` (quotients of polynomials over Q in the coordinates of the state); so an algebraic number is a constant only if it is a coordinate of the state. No cited theorem.

=== STATEMENTS
* reg_comp : a regular function after a map with regular coordinates
* FS_sh : g carries the forms at v for y to the forms at g v for g y
-/

/-! # Symmetry exact any dim: hosts

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Syd

open PT4.Dm PT4.Dm.Ct PT4.Fp PT4.Fdm

open PT4.Pa (iv iv_mul mul_iv eqm eqm_apply)

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.iv RQ rq_rat reg_rq)

theorem bd_ex {ι : Type} [Finite ι] (f : ι → ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, |f i| ≤ B := by
  have := Fintype.ofFinite ι
  exact ⟨∑ i, |f i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun i => Finset.single_le_sum (f := fun i => |f i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)⟩

theorem trS_ne {ν : Type} (m : Option ν) : (trS m).1 ≠ .inl 0 ∧ (trS m).2 ≠ .inl 0 := ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩

section

variable {st : Type} {E0 H0 : Finset (MvPolynomial st ℚ)}

/-- a regular function after a map with regular coordinates -/
theorem reg_comp {f : Basic E0 H0 → ℝ} (hf : Reg E0 H0 f) {φ : Basic E0 H0 → Basic E0 H0} (hφ : ∀ i, Reg E0 H0 fun y => (φ y).1 i) : Reg E0 H0 fun y => f (φ y) := by
  have P : ∀ p : MvPolynomial st ℚ, Reg E0 H0 fun y => ev (φ y).1 p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => simpa [ev] using (Reg.const a : Reg E0 H0 _)
    | add p q hp hq => simpa [ev] using hp.add hq
    | mul_X p i hp => simpa [ev] using hp.mul (hφ i)
  obtain ⟨p, q, h⟩ := hf
  have := (P p).div (P q) fun y => (h (φ y)).1
  simpa only [← (h _).2] using this

theorem reg_single {m : ℕ} (i a : Fin m) : Reg E0 H0 fun _ => (Pi.single i 1 : EV m) a := by
  simp only [Pi.single_apply]; split_ifs; exacts [Reg.one, Reg.zero]

variable {G Q ν : Type} [Group G] [Fintype Q] [MulAction G (Basic E0 H0)] (ar : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) {ze : Basic E0 H0 → ν → ℝ} (zr : ∀ j, Reg E0 H0 fun y => ze y j)

include ar zr

theorem slo_reg (v w : G × Q) (r) : Reg E0 H0 fun y => slo ze y v w r := by
  have z : ∀ (v : G × Q) j, Reg E0 H0 fun y => zz ze y v j := fun v j => reg_comp (zr j) (ar v.1⁻¹)
  have two : ∀ {f : Basic E0 H0 → ℝ}, Reg E0 H0 f → Reg E0 H0 fun y => f y / 2 := fun hf => by
    have := hf.div (Reg.const 2) fun _ => by norm_num
    simpa using this
  have o : ∀ m, Reg E0 H0 fun y => oo ze y v w m := fun m => by
    rcases m with _ | j
    · show Reg E0 H0 fun _ => sg v.2 w.2
      unfold sg; split_ifs
      exacts [Reg.one, (Reg.neg Reg.one), Reg.zero]
    · exact two ((z v j).sub (z w j))
  have e : ∀ m, Reg E0 H0 fun y => ev' ze y v w m := fun m => by
    rcases m with _ | j
    · exact Reg.zero
    · exact two ((z v j).add (z w j))
  rcases r with _ | ⟨m, k⟩ | ⟨m, j⟩
  · exact Reg.zero
  · fin_cases k
    exacts [two (o m), o m, PT4.Fdm.pow_reg (o m) 3]
  · exact (o m).mul (e j)

end

section

variable {D : ℕ} {N G Q Y ν : Type} [Group G] [MulAction G N] [Fintype G] [Fintype Q] [MulAction G Y] {X : SCmb D N (G × Q)} (cc : ∀ g v i, X.c (sh g v) i = g • X.c v i)
  {H : N → EV (D + 2)} {s : EV (D + 2)} {u : G × Q → EV (D + 2)} (R : SRl X H s u) {T : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2)} (hH : ∀ g n y, H (g • n) ⬝ᵥ T g y = H n ⬝ᵥ y) (hs : ∀ g y, s ⬝ᵥ T g y = s ⬝ᵥ y)
  {ze : Y → ν → ℝ} {τ : Fin (D + 1) → (Fin 3 ⊕ Mu ν) → Fin D → ℝ} {ep ka : ℝ}

include cc R hH hs

/-- g carries the forms at v for y to the forms at g v for g y -/
theorem FS_sh (g : G) (y : Y) (v) (i) (z) : FS X H s u τ ep ka (slp X ze (g • y)) (rS X (sh g v) i) ⬝ᵥ T g z = FS X H s u τ ep ka (slp X ze y) (rS X v i) ⬝ᵥ z := by
  rcases i with m | ⟨i, r⟩
  · show H (X.c (sh g v) m) ⬝ᵥ _ = H (X.c v m) ⬝ᵥ _; rw [cc, hH]
  · show FS X H s u τ ep ka _ (.inr (X.eg _ i, r)) ⬝ᵥ _ = FS X H s u τ ep ka _ (.inr (X.eg v i, r)) ⬝ᵥ _
    rw [FS_eg (slp_odd _), FS_eg (slp_odd _)]
    exact cut_sh cc R hH hs g v i r z (slp_sh cc g y v i r)

end

section

variable {D : ℕ} {N C : Type} [Fintype C] {X : SCmb D N C} {H : N → EV (D + 2)} {s : EV (D + 2)} {u : C → EV (D + 2)} (R : SRl X H s u)

/-- the frame at a corner -/
def fm (X : SCmb D N C) (H : N → EV (D + 2)) (s : EV (D + 2)) (ep : ℝ) (v : C) : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ := fun i => (Fin.snoc (α := fun _ => EV (D + 2)) (fun m => H (X.c v m)) (ep • s) : Fin (D + 2) → EV (D + 2)) i

theorem fm_c (ep : ℝ) (v : C) (y) (m : Fin (D + 1)) : (fm X H s ep v *ᵥ y) m.castSucc = H (X.c v m) ⬝ᵥ y := by
  show (Fin.snoc (α := fun _ => EV (D + 2)) (fun m => H (X.c v m)) (ep • s) : Fin (D + 2) → EV (D + 2)) m.castSucc ⬝ᵥ y = _
  rw [Fin.snoc_castSucc]

theorem fm_l (ep : ℝ) (v : C) (y) : (fm X H s ep v *ᵥ y) (Fin.last (D + 1)) = ep * (s ⬝ᵥ y) := by
  show (Fin.snoc (α := fun _ => EV (D + 2)) (fun m => H (X.c v m)) (ep • s) : Fin (D + 2) → EV (D + 2)) (Fin.last (D + 1)) ⬝ᵥ y = _
  rw [Fin.snoc_last, smul_dotProduct, smul_eq_mul]

include R in
theorem fm_det {ep : ℝ} (e0 : 0 < ep) (v : C) : (fm X H s ep v).det ≠ 0 := fun h => by
  obtain ⟨y, y0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  obtain ⟨t, rfl⟩ := R.uk v y fun m => by rw [← fm_c ep, hy]; rfl
  have := fm_l (X := X) (H := H) (s := s) ep v (t • u v)
  rw [hy, dotProduct_smul, R.us, smul_eq_mul, mul_one] at this
  have t0 : t = 0 := by have := this.symm; simpa [e0.ne'] using this
  exact y0 (by rw [t0, zero_smul])

end

section

variable {D : ℕ} {N G Q ν st : Type} [Group G] [MulAction G N] [Fintype N] [Fintype G] [Fintype Q] [Fintype ν] [Fintype st] {X : SCmb D N (G × Q)} (cc : ∀ g v i, X.c (sh g v) i = g • X.c v i)
  {H : N → EV (D + 2)} {s : EV (D + 2)} {u : G × Q → EV (D + 2)} (R : SRl X H s u) {T : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2)} (hH : ∀ g n y, H (g • n) ⬝ᵥ T g y = H n ⬝ᵥ y) (hs : ∀ g y, s ⬝ᵥ T g y = s ⬝ᵥ y)
  (hT : ∀ g g' z, T (g * g') z = T g (T g' z))
  {E0 H0 : Finset (MvPolynomial st ℚ)} (ne : (Basic E0 H0).Nonempty) [MulAction G (Basic E0 H0)] (ar : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i)
  {ze : Basic E0 H0 → ν → ℝ} (zr : ∀ j, Reg E0 H0 fun y => ze y j) (zb : ∀ y j, |ze y j| ≤ 1)
  {ep ka : ℝ} (Hr : ∀ n a, Reg E0 H0 fun _ => H n a) (sr : ∀ a, Reg E0 H0 fun _ => s a) (ur : ∀ v a, Reg E0 H0 fun _ => u v a) (Tr : ∀ g i a, Reg E0 H0 fun _ => T g (Pi.single i 1) a)

omit [Fintype N] [Fintype G] [Fintype Q] [Fintype ν] [Fintype st] in
theorem dot_reg {f g : EV (D + 2)} (hf : ∀ a, Reg E0 H0 fun _ => f a) (hg : ∀ a, Reg E0 H0 fun _ => g a) : Reg E0 H0 fun _ => f ⬝ᵥ g := Reg.dot (f := fun _ => f) (g := fun _ => g) hf hg

/-- the coordinate of an edge in the frame of the corner (1,q) -/
noncomputable def tfr (X : SCmb D N (G × Q)) (H : N → EV (D + 2)) (s : EV (D + 2)) (u : G × Q → EV (D + 2)) (ep : ℝ) (v : G × Q) (i : Fin (D + 1)) : EV (D + 2) := tau X H u v i ᵥ* iv (fm X H s ep v)

include R in
theorem tfr_dot (e0 : 0 < ep) (v i y) : tfr X H s u ep v i ⬝ᵥ (fm X H s ep v *ᵥ y) = tau X H u v i ⬝ᵥ y := by
  unfold tfr
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, iv_mul (fm_det R e0 v), Matrix.one_mulVec]

include Hr sr in
theorem fm_reg (er : Reg E0 H0 fun _ => ep) (v i a) : Reg E0 H0 fun _ => fm X H s ep v i a := by
  refine Fin.lastCases ?_ (fun m => ?_) i
  · simp only [fm, Fin.snoc_last]; exact er.mul (sr a)
  · simp only [fm, Fin.snoc_castSucc]; exact Hr _ a

include R Hr sr ur in
theorem tfr_reg (e0 : 0 < ep) (er : Reg E0 H0 fun _ => ep) (v i a) : Reg E0 H0 fun _ => tfr X H s u ep v i a := by
  have tr : ∀ a, Reg E0 H0 fun _ => tau X H u v i a := fun a =>
    ((PT4.Fa.Reg.inv (dot_reg (Hr (X.c v i)) (ur (X.fl v i))) fun _ => (R.en v i).ne').mul (Hr (X.c v i) a)).sub
      ((PT4.Fa.Reg.inv (dot_reg (Hr (X.c (X.fl v i) i)) (ur v)) fun _ => (R.en' v i).ne').mul (Hr (X.c (X.fl v i) i) a))
  exact dot_reg tr fun j => Reg.iv (A := fun _ => fm X H s ep v) (fm_reg Hr sr er v) (fun _ => fm_det R e0 v) j a

/-- the star at the corner (1,q) in its frame -/
noncomputable def pst (X : SCmb D N (G × Q)) (H : N → EV (D + 2)) (s : EV (D + 2)) (u : G × Q → EV (D + 2)) (τ : Fin (D + 1) → (Fin 3 ⊕ Mu ν) → Fin D → ℝ) (ze : Basic E0 H0 → ν → ℝ) (ep ka : ℝ) (q : Q) (y : Basic E0 H0) : Fin (D + 1) ⊕ Fin (D + 1) × (Fin 3 ⊕ Mu ν) → EV (D + 2)
  | .inl m => LSs τ (.inl m)
  | .inr (i, r) => LSs τ (.inr (i, r)) - (ep * (ka * slp X ze y ((1 : G), q) i r)) • tfr X H s u ep (1, q) i

omit [Fintype N] [Fintype G] [Fintype Q] [Fintype st] in
theorem LSs_reg {τ : Fin (D + 1) → (Fin 3 ⊕ Mu ν) → Fin D → ℝ} (h3 : ∀ a r s, τ a r s ∈ RQ) (i a) : Reg E0 H0 fun _ => LSs τ i a := by
  rcases i with m | ⟨i, r⟩
  · exact reg_single _ _
  · have : LSs τ (.inr (i, r)) a = ∑ j, τ i r j * (Pi.single (i.succAbove j).castSucc 1 : EV (D + 2)) a - (Pi.single (Fin.last (D + 1)) 1 : EV (D + 2)) a := by simp [LSs]
    rw [this]
    exact (Reg.sum _ fun j => (reg_rq (h3 i r j)).mul (reg_single _ _)).sub (reg_single _ _)

include R ar zr Hr sr ur in
theorem pst_reg {τ : Fin (D + 1) → (Fin 3 ⊕ Mu ν) → Fin D → ℝ} (h3 : ∀ a r s, τ a r s ∈ RQ) (e0 : 0 < ep) (er : Reg E0 H0 fun _ => ep) (kr : Reg E0 H0 fun _ => ka) (q i a) : Reg E0 H0 fun y => pst X H s u τ ze ep ka q y i a := by
  rcases i with m | ⟨i, r⟩
  · exact LSs_reg (E0 := E0) (H0 := H0) h3 (.inl m) a
  · exact (LSs_reg h3 (.inr (i, r)) a).sub ((er.mul (kr.mul (slo_reg ar zr _ _ r))).mul (tfr_reg R Hr sr ur e0 er _ i a))

include zb in
theorem pst_near {τ : Fin (D + 1) → (Fin 3 ⊕ Mu ν) → Fin D → ℝ} {ε B : ℝ} (e0 : 0 < ep) (k0 : 0 < ka) (ε0 : 0 < ε) (hB : ∀ v i a, |tfr X H s u ep v i a| ≤ B) (small : ep * (ka * (B + 1)) < ε) (q y i a) : |pst X H s u τ ze ep ka q y i a - LSs τ i a| < ε := by
  rcases i with m | ⟨i, r⟩
  · show |LSs τ (.inl m) a - LSs τ (.inl m) a| < ε; rw [sub_self, abs_zero]; exact ε0
  · show |LSs τ (.inr (i, r)) a - (ep * (ka * slp X ze y ((1 : G), q) i r)) * tfr X H s u ep (1, q) i a - LSs τ (.inr (i, r)) a| < ε
    rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos e0, abs_of_pos k0]
    refine lt_of_le_of_lt ?_ small
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ k0.le) e0.le
    have h1 : |slp X ze y ((1 : G), q) i r| ≤ 1 := slo_abs ze zb y _ _ r
    have h2 := hB (1, q) i a
    nlinarith [abs_nonneg (tfr X H s u ep (1, q) i a), abs_nonneg (slp X ze y ((1 : G), q) i r)]

include R in
theorem pst_dot {τ : Fin (D + 1) → (Fin 3 ⊕ Mu ν) → Fin D → ℝ} (e0 : 0 < ep) (q y i z) : FS X H s u τ ep ka (slp X ze y) (rS X ((1 : G), q) i) ⬝ᵥ z = pst X H s u τ ze ep ka q y i ⬝ᵥ (fm X H s ep ((1 : G), q) *ᵥ z) := by
  rcases i with m | ⟨i, r⟩
  · show H _ ⬝ᵥ z = LSs τ (.inl m) ⬝ᵥ _; rw [LSR_inl, fm_c]
  · show FS X H s u τ ep ka _ (.inr (X.eg _ i, r)) ⬝ᵥ z = (LSs τ (.inr (i, r)) - _ • tfr X H s u ep (1, q) i) ⬝ᵥ _
    rw [FS_eg (slp_odd y), sub_dotProduct, smul_dotProduct, tfr_dot R e0, LSR_inr, cut_dot]
    simp only [fm_c, fm_l, smul_eq_mul]; ring

end

end PT4.Syd
