/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GroupWithMarkedFaces.Depth
public import Library.FacesNoSymmetry.Hosts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: a part of the proof of Lemma 3.4. Written from the Lean proof.

hosts1. (1) Near one table in general position all tables are good for one number delta and satisfy the condition that A(0) - 2 A(o/2) + A(o) is not 0. This set of tables is open and not empty. (2) The theorem on good tables gives rational tables in it, one for each orbit of edges, that serve all q at once, with a tolerance eps_q for each q. (3) There is a depth e1 below all bounds, and by inv_low there is an invariant depth e below it. (4) Each slope has an absolute value of at most 1 + slope^2. Choose a positive regular function c1 below the finitely many quotients that make the slopes small against delta and against eps_q, and make it invariant by inv_low. (5) In the coordinates of the corner (1, q), given by its D + 1 forms and the cap form, the wanted forms differ from the forms of the table by less than eps_q. So the host theorem gives the hosts, and the linear change of coordinates takes them to the corner.

=== STATEMENTS
* hosts1 : There are a number delta, positive regular functions e <= 1 and c that G does not change, and rational tables, constant on the orbits of the edges, that satisfy the bounds of the cut cone, such that for each q and each N there is a family over S of rigid hosts at the corner (1, q) with at least N vertices and with the prescribed forms.
-/

/-! # Group with marked faces: hosts

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Gf

export PT4.Pa (iv)

open PT4.Dm PT4.Jc PT4.Syd PT4.Fp

open PT4.Fdm (TabR tab_open gl_core)

open PT4.Jc.Ns (GoodTablesN)

open PT4.Dm.Ct (hz hz_c hz_l hz_dot)

open PT4.Pa (iv_mul mul_iv)

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv fam_low RQ rq_rat reg_rq)

section

variable {D : ℕ} {G N L B : Type} {J : G → Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] [∀ v, Fintype (J v)] {C : CombJ D G N L B J}

variable {st : Type} {E0 H0 : Finset (MvPolynomial st ℚ)} {H : Basic E0 H0 → N → EV (D + 2)} {s : EV (D + 2)} {u : Basic E0 H0 → G → EV (D + 2)} {f : Basic E0 H0 → B → EV (D + 2)}
  (Hr : ∀ n a, Reg E0 H0 fun y => H y n a) (ur : ∀ v a, Reg E0 H0 fun y => u y v a) (fr : ∀ b a, Reg E0 H0 fun y => f y b a) (R : ∀ y, RlzJ C (H y) s (u y) (f y))

include Hr ur R

theorem tau_reg (l : L) (a) : Reg E0 H0 fun y => tauF C (H y) (u y) l a := by
  have k : ∀ v w, (∃ a, C.ed v a = l) → (∃ a, C.ed w a = l) → v ≠ w → Reg E0 H0 fun y => alF C (H y) (u y) v w l a := fun v w h1 h2 hv => by
    simp only [alF, Pi.smul_apply, smul_eq_mul]
    exact (Reg.inv (Reg.dot (Hr _) (ur _)) fun y => (op_pos (R y) h1 h2 hv).2.ne').mul (Hr _ _)
  simp only [tauF, Pi.sub_apply]
  exact (k _ _ (C.at0 l) (C.at1 l) (C.ne l)).sub (k _ _ (C.at1 l) (C.at0 l) (C.ne l).symm)

include fr in
theorem Bf_reg {t : Basic E0 H0 → EV (D + 2)} (tr : ∀ a, Reg E0 H0 fun y => t y a) : Reg E0 H0 fun y => Bf (u y) (f y) (t y) := by
  unfold Bf
  exact Reg.one.add ((Reg.sum _ fun v => (Reg.dot tr (ur v)).mul (Reg.dot tr (ur v))).add (Reg.sum _ fun b => (Reg.dot tr (fr b)).mul (Reg.dot tr (fr b))))

end

variable {D : ℕ} {G Q N L B ν st : Type} [Group G] [Fintype G] [Fintype Q] [Fintype N] [Fintype L] [Fintype B] [Fintype ν] [Fintype st] [MulAction G N] [MulAction G L] [MulAction G B]
  {J : Q → Type} [∀ q, Fintype (J q)] {C : CombJ D (G × Q) N L B fun v => J v.2} (S : GNam C)
  {E0 H0 : Finset (MvPolynomial st ℚ)} [MulAction G (Basic E0 H0)] (ar : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i)
  {T : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2)} {H : Basic E0 H0 → N → EV (D + 2)} {s : EV (D + 2)} {u : Basic E0 H0 → G × Q → EV (D + 2)} {f : Basic E0 H0 → B → EV (D + 2)} (E : GEq T H s u f)
  (Hr : ∀ n a, Reg E0 H0 fun y => H y n a) (sr : ∀ a, Reg E0 H0 fun _ => s a) (ur : ∀ v a, Reg E0 H0 fun y => u y v a) (fr : ∀ b a, Reg E0 H0 fun y => f y b a) (R : ∀ y, RlzJ C (H y) s (u y) (f y))
  {ze : Basic E0 H0 → ν → ℝ} (zr : ∀ j, Reg E0 H0 fun y => ze y j)

/-- the parameters -/
structure Par (S : GNam C) (H : Basic E0 H0 → N → EV (D + 2)) (s : EV (D + 2)) (u : Basic E0 H0 → G × Q → EV (D + 2)) (f : Basic E0 H0 → B → EV (D + 2)) (ze : Basic E0 H0 → ν → ℝ) (δ : ℝ) (e c : Basic E0 H0 → ℝ) (Tb : L → (Fin 3 ⊕ Mu ν) → Fin D → ℝ) : Prop where
  tr : ∀ l, TabR δ (Tb l)
  tp : ∀ l, Trip trS (Tb l)
  tg : ∀ (g : G) l, Tb (g • l) = Tb l
  e1 : ∀ y, e y ≤ 1
  sm : ∀ y, SmJ C (H y) s (f y) (e y)
  ei : ∀ (g : G) y, e (g • y) = e y
  c0 : ∀ y, 0 < c y
  ci : ∀ (g : G) y, c (g • y) = c y
  pg : ∀ y, ParG δ C (H y) s (tauF C (H y) (u y)) fun l r => c y * slo ze y (C.e0 l) (C.e1 l) r

/-- the forms -/
noncomputable def FG (C : CombJ D (G × Q) N L B fun v => J v.2) (Tb : L → (Fin 3 ⊕ Mu ν) → Fin D → ℝ) (H : Basic E0 H0 → N → EV (D + 2)) (s : EV (D + 2)) (u : Basic E0 H0 → G × Q → EV (D + 2)) (ze : Basic E0 H0 → ν → ℝ) (e c : Basic E0 H0 → ℝ) (y : Basic E0 H0) : N ⊕ L × (Fin 3 ⊕ Mu ν) → EV (D + 2) :=
  cutG C Tb (H y) s (tauF C (H y) (u y)) (e y) fun l r => c y * slo ze y (C.e0 l) (C.e1 l) r

include S ar Hr sr ur fr R zr in
/-- the parameters and the hosts at the corners (1,q) -/
theorem hosts1 (hD : 2 ≤ D) (GT : GoodTablesN D) (hne : (Basic E0 H0).Nonempty) : ∃ (δ : ℝ) (e c : Basic E0 H0 → ℝ) (Tb : L → (Fin 3 ⊕ Mu ν) → Fin D → ℝ), Par S H s u f ze δ e c Tb ∧
    ∀ (q : Q) (N0 B' k' : ℕ), FServedG True B' k' E0 H0 N0 (fun y => capJ C (H y) s (e y) ((1 : G), q)) fun y i => FG C Tb H s u ze e c y (rrJ C ((1 : G), q) i) := by
  classical
  -- a table near which all is well
  obtain ⟨δ, W, oW, nW, hW⟩ := tab_open (Mu ν) hD
  have o3 : ∀ x : Option ν × Fin D, IsOpen {α : (Fin 3 ⊕ Mu ν) → Fin D → ℝ | α (.inl 0) x.2 - 2 * α (trS x.1).1 x.2 + α (trS x.1).2 x.2 ≠ 0} := fun s => isOpen_ne_fun (by fun_prop) continuous_const
  have d3 := dense_iInter_of_isOpen o3 fun x : Option ν × Fin D => trip_dense (trS_ne x.1).1 (trS_ne x.1).2 x.2
  obtain ⟨α0, w0, t0⟩ := d3.inter_open_nonempty W oW nW
  have oW' := oW.inter (isOpen_iInter_of_finite o3)
  set W' := W ∩ ⋂ x : Option ν × Fin D, {α : (Fin 3 ⊕ Mu ν) → Fin D → ℝ | α (.inl 0) x.2 - 2 * α (trS x.1).1 x.2 + α (trS x.1).2 x.2 ≠ 0} with hW'
  have mW' : α0 ∈ W' := ⟨w0, t0⟩
  let L0 : Type := MulAction.orbitRel.Quotient G L
  have : Finite L0 := Quotient.finite _
  let mk : L → L0 := fun l => Quotient.mk (MulAction.orbitRel G L) l
  have mkg : ∀ (g : G) l, mk (g • l) = mk l := fun g l => Quotient.sound (s := MulAction.orbitRel G L) (MulAction.mem_orbit l g)
  have near : ∀ᶠ T : L0 → (Fin 3 ⊕ Mu ν) → Fin D → ℝ in 𝓝 fun _ => α0, ∀ l, T l ∈ W' := by
    rw [eventually_all]; intro l
    exact (continuous_apply l).continuousAt (x := fun _ => α0) (oW'.mem_nhds mW')
  obtain ⟨T0, hT0, Ta, -, TG⟩ := GT (Mu ν) Q L0 J (fun q => C.ax ((1 : G), q)) (fun q => C.q ((1 : G), q)) (fun q a => mk (C.ed ((1 : G), q) a)) (fun q => C.qp ((1 : G), q)) (fun q a b h => by
      have h : mk (C.ed ((1 : G), q) a) = mk (C.ed ((1 : G), q) b) := h
      obtain ⟨g, hg⟩ : C.ed ((1 : G), q) b ∈ MulAction.orbit G (C.ed ((1 : G), q) a) := Quotient.exact h.symm
      exact S.orb g ((1 : G), q) a b hg) δ (fun _ => α0) (near.mono fun T h l => hW _ (h l).1) _ near
  choose S0 ε ε0 HG using TG
  let Tb : L → (Fin 3 ⊕ Mu ν) → Fin D → ℝ := fun l => T0 (mk l)
  have hT : ∀ l, TabR δ (Tb l) := fun l => hW _ (hT0 _).1
  have Tr := fun l a => tau_reg Hr ur R l a
  -- the depth
  obtain ⟨e1, er1, he1⟩ := depth_e (C := C) (s := fun _ => s) Hr sr ur fr R
  obtain ⟨e, er, he, ei⟩ := inv_low ar er1 fun y => (he1 y).1
  have e0 := fun y => (he y).1
  have ele : ∀ y, e y ≤ 1 := fun y => (he y).2.trans (he1 y).2.1
  -- the size of the slopes
  have sr' : ∀ l r, Reg E0 H0 fun y => 1 + slo ze y (C.e0 l) (C.e1 l) r * slo ze y (C.e0 l) (C.e1 l) r := fun l r => Reg.one.add ((slo_reg ar zr _ _ r).mul (slo_reg ar zr _ _ r))
  have sp : ∀ y l r, 0 < 1 + slo ze y (C.e0 l) (C.e1 l) r * slo ze y (C.e0 l) (C.e1 l) r := fun y l r => by have := mul_self_nonneg (slo ze y (C.e0 l) (C.e1 l) r); linarith
  have sa : ∀ y l r, |slo ze y (C.e0 l) (C.e1 l) r| ≤ 1 + slo ze y (C.e0 l) (C.e1 l) r * slo ze y (C.e0 l) (C.e1 l) r := fun y l r => by
    rcases abs_cases (slo ze y (C.e0 l) (C.e1 l) r) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [sq_nonneg (slo ze y (C.e0 l) (C.e1 l) r - 1), sq_nonneg (slo ze y (C.e0 l) (C.e1 l) r + 1)]
  have Kp : ∀ y v l, 0 < Kb C (H y) s v (tauF C (H y) (u y) l) := fun y v l => (abs_nonneg _).trans_lt (bddE (R y) v (tauF C (H y) (u y) l) one_pos le_rfl 0)
  obtain ⟨δ', d1, d2⟩ : ∃ δ' : ℚ, 0 < (δ' : ℝ) ∧ (δ' : ℝ) ≤ 1 / 1000 ∧ ((δ' : ℝ) ≤ δ ∨ IsEmpty L) := by
    rcases isEmpty_or_nonempty L with h | ⟨⟨l⟩⟩
    · exact ⟨1 / 1000, by norm_num, by norm_num, .inr h⟩
    · obtain ⟨x, a, b⟩ := exists_rat_btwn (lt_min (hT l).d0 (show (0 : ℝ) < 1 / 1000 by norm_num))
      exact ⟨x, a, (b.trans_le (min_le_right _ _)).le, .inl (b.trans_le (min_le_left _ _)).le⟩
  have eq : ∀ q, ∃ x : ℚ, 0 < (x : ℝ) ∧ (x : ℝ) < ε q := fun q => exists_rat_btwn (ε0 q)
  choose εr εr0 εr1 using eq
  obtain ⟨c1, cr1, hc1⟩ := fam_low (E0 := E0) (H0 := H0) (ι := (L × (Fin 3 ⊕ Mu ν)) ⊕ (Q × L × (Fin 3 ⊕ Mu ν)))
    (Sum.elim (fun p y => (δ' : ℝ) * ((1 + slo ze y (C.e0 p.1) (C.e1 p.1) p.2 * slo ze y (C.e0 p.1) (C.e1 p.1) p.2) * Bf (u y) (f y) (tauF C (H y) (u y) p.1))⁻¹)
      fun p y => (εr p.1 : ℝ) * ((1 + slo ze y (C.e0 p.2.1) (C.e1 p.2.1) p.2.2 * slo ze y (C.e0 p.2.1) (C.e1 p.2.1) p.2.2) * Kb C (H y) s ((1 : G), p.1) (tauF C (H y) (u y) p.2.1))⁻¹) (by
      rintro (⟨l, r⟩ | ⟨q, l, r⟩)
      · exact (Reg.const δ').mul (Reg.inv ((sr' l r).mul (Bf_reg Hr ur fr R (Tr l))) fun y => (mul_pos (sp y l r) (Bf_pos _)).ne')
      · exact (Reg.const (εr q)).mul (Reg.inv ((sr' l r).mul (Kb_reg (s := fun _ => s) Hr sr R _ (Tr l))) fun y => (mul_pos (sp y l r) (Kp y _ l)).ne')) (by
      rintro (⟨l, r⟩ | ⟨q, l, r⟩) y
      · exact mul_pos d1 (inv_pos.2 (mul_pos (sp y l r) (Bf_pos _)))
      · exact mul_pos (εr0 q) (inv_pos.2 (mul_pos (sp y l r) (Kp y _ l))))
  obtain ⟨c, cr, hc, ci⟩ := inv_low ar cr1 fun y => (hc1 y).1
  have c0 := fun y => (hc y).1
  have B1 : ∀ y l r, c y * ((1 + slo ze y (C.e0 l) (C.e1 l) r * slo ze y (C.e0 l) (C.e1 l) r) * Bf (u y) (f y) (tauF C (H y) (u y) l)) ≤ δ' := fun y l r => by
    have h : c1 y < (δ' : ℝ) * ((1 + slo ze y (C.e0 l) (C.e1 l) r * slo ze y (C.e0 l) (C.e1 l) r) * Bf (u y) (f y) (tauF C (H y) (u y) l))⁻¹ := (hc1 y).2.2 (.inl (l, r))
    have p := mul_pos (sp y l r) (Bf_pos (u := u y) (f := f y) (tauF C (H y) (u y) l))
    rw [← div_eq_mul_inv, lt_div_iff₀ p] at h
    exact (mul_le_mul_of_nonneg_right (hc y).2 p.le).trans h.le
  have B2 : ∀ y q l r, c y * ((1 + slo ze y (C.e0 l) (C.e1 l) r * slo ze y (C.e0 l) (C.e1 l) r) * Kb C (H y) s ((1 : G), q) (tauF C (H y) (u y) l)) < ε q := fun y q l r => by
    have h : c1 y < (εr q : ℝ) * ((1 + slo ze y (C.e0 l) (C.e1 l) r * slo ze y (C.e0 l) (C.e1 l) r) * Kb C (H y) s ((1 : G), q) (tauF C (H y) (u y) l))⁻¹ := (hc1 y).2.2 (.inr (q, l, r))
    have p := mul_pos (sp y l r) (Kp y ((1 : G), q) l)
    rw [← div_eq_mul_inv, lt_div_iff₀ p] at h
    exact ((mul_le_mul_of_nonneg_right (hc y).2 p.le).trans h.le).trans_lt (εr1 q)
  have PG : ∀ y, ParG δ C (H y) s (tauF C (H y) (u y)) fun l r => c y * slo ze y (C.e0 l) (C.e1 l) r := fun y => ⟨fun l r z hz => by
    have s0 : 0 ≤ s ⬝ᵥ z := by
      by_cases q : z = 0
      · rw [q, dotProduct_zero]
      · exact ((R y).s_pos hz q).le
    have h : |c y * slo ze y (C.e0 l) (C.e1 l) r * (tauF C (H y) (u y) l ⬝ᵥ z)| ≤ δ' * (s ⬝ᵥ z) := by
      rw [abs_mul, abs_mul, abs_of_pos (c0 y)]
      calc _ ≤ c y * (1 + slo ze y (C.e0 l) (C.e1 l) r * slo ze y (C.e0 l) (C.e1 l) r) * (Bf (u y) (f y) (tauF C (H y) (u y) l) * (s ⬝ᵥ z)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (sa y l r) (c0 y).le) (Bf_bd (R y) _ hz) (abs_nonneg _) (mul_nonneg (c0 y).le (sp y l r).le)
        _ = c y * ((1 + slo ze y (C.e0 l) (C.e1 l) r * slo ze y (C.e0 l) (C.e1 l) r) * Bf (u y) (f y) (tauF C (H y) (u y) l)) * (s ⬝ᵥ z) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (B1 y l r) s0
    refine ⟨h.trans (mul_le_mul_of_nonneg_right (d2.2.resolve_right fun i => i.false l) s0), (le_abs_self _).trans (h.trans ?_)⟩
    have := mul_le_mul_of_nonneg_right d2.1 s0; linarith⟩
  refine ⟨δ, e, c, Tb, ⟨hT, fun l i x => Set.mem_iInter.1 (hT0 (mk l)).2 (i, x), fun g l => by show T0 _ = T0 _; rw [mkg], ele, fun y => smJ_mono (R y) (he1 y).2.2 (e0 y) (he y).2, ei, c0, ci, PG⟩, fun q N0 B' k' => ?_⟩
  -- the hosts
  let v : G × Q := ((1 : G), q)
  have dt := fun y => (R y).Md_det v (e0 y).ne'
  have Mr := fun i j => Md_reg (C := C) (s := fun _ => s) Hr sr er e0 v i j
  let ϑ : Basic E0 H0 → L → EV (D + 2) := fun y l => tauF C (H y) (u y) l ᵥ* iv (Md C (H y) s v (e y))
  have hϑ : ∀ j l y, ϑ j l ⬝ᵥ (Md C (H j) s v (e j) *ᵥ y) = tauF C (H j) (u j) l ⬝ᵥ y := fun j l y => by
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, iv_mul (dt j), Matrix.one_mulVec]
  have ϑr : ∀ l i, Reg E0 H0 fun y => ϑ y l i := fun l i => Reg.dot (Tr l) fun j => Reg.iv Mr dt j i
  let p' : Basic E0 H0 → Fin (D + 1) ⊕ J q × (Fin 3 ⊕ Mu ν) → EV (D + 2) := fun j => fun
    | .inl m => LSJ (C.q v) (fun a => Tb (C.ed v a)) (.inl m)
    | .inr (a, r) => LSJ (C.q v) (fun a => Tb (C.ed v a)) (.inr (a, r)) - (c j * slo ze j (C.e0 (C.ed v a)) (C.e1 (C.ed v a)) r) • ϑ j (C.ed v a)
  have sg : ∀ (i m : Fin (D + 2)), (Pi.single i 1 : EV (D + 2)) m ∈ RQ := fun i m => by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  have := HG q st E0 H0 hne N0 B' k' (fun _ => (hz D)) p' (fun a => reg_rq (by
      refine Fin.lastCases ?_ (fun m => ?_) a
      · rw [hz_l]; exact neg_mem (by exact_mod_cast rq_rat 40)
      · rw [hz_c]; exact one_mem _)) (by
    rintro (m | ⟨a, r⟩) i
    · exact reg_rq (sg _ _)
    · refine Reg.sub (reg_rq ?_) ((cr.mul (slo_reg ar zr _ _ r)).mul (ϑr _ _))
      simp only [LSJ, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact sub_mem (sum_mem fun i _ => mul_mem (Ta _ _ _) (sg _ _)) (sg _ _)) (fun j a => by rw [sub_self, abs_zero]; exact ε0 q) (by
    rintro j (m | ⟨a', r⟩) i
    · show |_ - _| < _; rw [sub_self, abs_zero]; exact ε0 q
    · show |(LSJ (C.q v) (fun a => Tb (C.ed v a)) (.inr (a', r)) i - (c j * slo ze j (C.e0 (C.ed v a')) (C.e1 (C.ed v a')) r) * ϑ j (C.ed v a') i) - LSJ (C.q v) (fun a => Tb (C.ed v a)) (.inr (a', r)) i| < _
      rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_mul, abs_of_pos (c0 j)]
      have b1 := (bddE (R j) v (tauF C (H j) (u j) (C.ed v a')) (e0 j) (ele j) i).le
      calc _ ≤ c j * (1 + slo ze j (C.e0 (C.ed v a')) (C.e1 (C.ed v a')) r * slo ze j (C.e0 (C.ed v a')) (C.e1 (C.ed v a')) r) * Kb C (H j) s v (tauF C (H j) (u j) (C.ed v a')) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (sa j _ r) (c0 j).le) b1 (abs_nonneg _) (mul_nonneg (c0 j).le (sp j _ r).le)
        _ = c j * ((1 + slo ze j (C.e0 (C.ed v a')) (C.e1 (C.ed v a')) r * slo ze j (C.e0 (C.ed v a')) (C.e1 (C.ed v a')) r) * Kb C (H j) s v (tauF C (H j) (u j) (C.ed v a'))) := by ring
        _ < ε q := B2 j q _ r)
  refine this.gl (M := fun y => Md C (H y) s v (e y)) dt Mr e (fun y _ => e y) e0 (fun y _ => e0 y) (fun j y => ?_) ?_
  · rw [hz_dot, capJ_dot, Md_4]
    simp only [Md_c]
    rw [← Finset.mul_sum, mul_sub, ← mul_assoc, mul_inv_cancel₀ (e0 j).ne', one_mul]; ring
  · rintro j (m | ⟨a', r⟩) y
    · show H j (C.Hv v m) ⬝ᵥ y = e j * (LSJ _ _ (.inl m) ⬝ᵥ _)
      rw [LSJ_inl, Md_c, ← mul_assoc, mul_inv_cancel₀ (e0 j).ne', one_mul]
    · show EcG (Tb (C.ed v a')) (e j) (fun r => c j * slo ze j (C.e0 (C.ed v a')) (C.e1 (C.ed v a')) r) (fun i => H j (C.tri (C.ed v a') i)) s (tauF C (H j) (u j) (C.ed v a')) r ⬝ᵥ y = e j * ((LSJ _ _ (.inr (a', r)) - (c j * slo ze j (C.e0 (C.ed v a')) (C.e1 (C.ed v a')) r) • ϑ j (C.ed v a')) ⬝ᵥ _)
      rw [sub_dotProduct, smul_dotProduct, hϑ, LSJ_inr, Md_4, EcG_dot, smul_eq_mul]
      have qt : ∀ i, C.Hv v (C.q v a' i) = C.tri (C.ed v a') i := fun i => C.qt v a' i
      simp only [Md_c, qt]
      have : ∑ i, Tb (C.ed v a') r i * (H j (C.tri (C.ed v a') i) ⬝ᵥ y) = e j * ∑ i, Tb (C.ed v a') r i * ((e j)⁻¹ * (H j (C.tri (C.ed v a') i) ⬝ᵥ y)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        have := (e0 j).ne'
        field_simp
      rw [this]; ring

end PT4.Gf
