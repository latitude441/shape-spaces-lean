/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.SmallCopies
public import Library.FacetsJointCompact.GrowStep

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`smallExt : GrowOf → SmallExt`. For a configuration (p_j, phi_j, a_j, c_j) over a compact S and a path of matrices P_j there is r0 > 0 such that for each 0 < r <= r0 the copies c_j(y0) + r P_j(y0) P_j(y)^-1 (p_j(y) - c_j(y)) are a configuration with the constant forms phi_j(y0) and the constant centres c_j(y0), and they are facets, in the hyperplanes of these forms, of one family of 4-polytopes with one table.

`SmallExt`: the small copies at the constant places have an extension.
Let D_r = diag(1, r, r, r) and A = P_j(y0) D_r P_j(y)^-1. As phi_j(y) P_j(y) = (1, 0, 0, 0) and the first column of P_j(y) is c_j(y): phi_j(y0) A = phi_j(y), A c_j(y) = c_j(y0), the small copy is A p_j(y), and A takes the box of P_j(y) to P_j(y0) D_r [box]. So the copies are cones over polytopes with the old tables.
(1) phi_i(y0) . c_j(y0) < 1 for i != j, because c_j is a convex sum of the p_j. So for small rho the constant boxes P_j(y0) D_rho [box] are on the sides phi_i < 1: `core_ext` gives an extension of them. In the same way phi_i < 1 on the small copies for r <= 1/K (S is compact).
(2) The slab of `Hom4.sl` from p_j to the box of P_j(y) goes with A to a slab from the small copy; with the factor s = rho/r at the second end this end is the box P_j(y0) D_rho [box] for each y. A form l has the value l(1, 0) + (s - 1) l(1, c_j) at (1, 0), and l(1, c_j) > 0, so (6.1) holds for s >= s0 (S is compact).
(3) `GrowOf` makes one step of each slab, and `growStep` changes the facets of the core to the small copies. The sum of the forms is the first coordinate.

Notes on the statements. The proposition is that with no change. `GrowOf` is the only hypothesis. No cited theorem.

=== STATEMENTS
* sm_am : The small copy is the linear image
* bx_am : The image of the box, made larger by the factor s
* cl : a centre is on the side phi_i < 1 of each other body
* cfg_sm : THE SMALL COPIES ARE A CONFIGURATION, if they are on the right sides
* smallExt : **small copies at the constant places have an extension**
-/

/-! # Facets joint compact: small extension

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Jq

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp unitInterval

/-- diag(1, r, r, r) -/
def Dg (r : ℝ) : M4 := diagonal (vecCons 1 fun _ => r)

theorem dg_mul (r s : ℝ) : Dg r * Dg s = Dg (r * s) := by
  unfold Dg; rw [diagonal_mul_diagonal]; congr 1; funext k; refine Fin.cases ?_ (fun k => ?_) k <;> simp

theorem dg_one : Dg 1 = 1 := by
  unfold Dg; rw [← diagonal_one]; congr 1; funext k; refine Fin.cases ?_ (fun k => ?_) k <;> simp

theorem dg_e (r : ℝ) : Pi.single 0 1 ᵥ* Dg r = Pi.single 0 1 := by
  unfold Dg; funext k; rw [vecMul_diagonal]; refine Fin.cases ?_ (fun k => ?_) k <;> simp

theorem dg_e' (r : ℝ) : Dg r *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  unfold Dg; funext k; rw [mulVec_diagonal]; refine Fin.cases ?_ (fun k => ?_) k <;> simp

theorem dg_eq {w : EV 4} (w0 : w 0 = 1) (r : ℝ) : Pi.single 0 1 + r • (w - Pi.single 0 1) = Dg r *ᵥ w := by
  unfold Dg; funext k; rw [mulVec_diagonal]; refine Fin.cases ?_ (fun k => ?_) k <;> simp [w0]

section

variable {S : Type} [TopologicalSpace S] {J : Type} [Fintype J] {U Φ : J → Type} [∀ j, Fintype (U j)] [∀ j, Fintype (Φ j)] {p : S → ∀ j, U j → EV 4} {m : S → ∀ j, Φ j → EV 4} {Z : ∀ j, Φ j → U j → Prop} {φ : J → S → EV 4} {a : J → S → ℝ} {c : J → S → EV 4} {P : J → I × S → M4} {y0 : S}

/-- the map to the small copy, and its inverse -/
noncomputable def Am (P : J → I × S → M4) (y0 : S) (r : ℝ) (j : J) (y : S) : M4 := P j (1, y0) * Dg r * (P j (1, y))⁻¹

noncomputable def Bm' (P : J → I × S → M4) (y0 : S) (r : ℝ) (j : J) (y : S) : M4 := P j (1, y) * Dg r⁻¹ * (P j (1, y0))⁻¹

theorem inv_ct {M : S → M4} (h : ∀ a b, Continuous fun y => M y a b) (d : ∀ y, (M y).det ≠ 0) (a b : Fin 4) : Continuous fun y => (M y)⁻¹ a b := by
  have h' : Continuous M := continuous_matrix h
  have : (fun y => (M y)⁻¹ a b) = fun y => (M y).det⁻¹ * (M y).adjugate a b := by
    funext y; rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [this]
  exact (h'.matrix_det.inv₀ d).mul (h'.matrix_adjugate.matrix_elem a b)

theorem Hom4.un (N : Hom4 p φ c P y0) (j : J) (y : S) : IsUnit (P j (1, y)).det := (N.dt j _).isUnit

theorem Hom4.c1' (N : Hom4 p φ c P y0) (j : J) (y : S) : P j (1, y) *ᵥ Pi.single 0 1 = c j y := by rw [mulVec_single_one]; funext a; exact N.c1 j y a

theorem Hom4.ph (C : Cfg p m Z φ a c) (N : Hom4 p φ c P y0) (j : J) (y : S) : φ j y ᵥ* P j (1, y) = Pi.single 0 1 := by
  funext k; refine Fin.cases ?_ (fun k => ?_) k
  · have : (φ j y ᵥ* P j (1, y)) 0 = φ j y ⬝ᵥ c j y := by rw [← N.c1', dotProduct_mulVec, dotProduct_single_one]
    rw [this, C.oc]; simp
  · rw [Pi.single_eq_of_ne (Fin.succ_ne_zero k)]; exact N.fr j y k

theorem Hom4.ct1 (N : Hom4 p φ c P y0) (j : J) (a b) : Continuous fun y => P j (1, y) a b := (N.ct j a b).comp (continuous_const.prodMk continuous_id)

theorem am_ct (N : Hom4 p φ c P y0) (r : ℝ) (j : J) (a b) : Continuous fun y => Am P y0 r j y a b :=
  (continuous_const.matrix_mul (continuous_matrix (inv_ct (N.ct1 j) fun y => N.dt j _))).matrix_elem a b

theorem bm_ct (N : Hom4 p φ c P y0) (r : ℝ) (j : J) (a b) : Continuous fun y => Bm' P y0 r j y a b :=
  (((continuous_matrix (N.ct1 j)).matrix_mul continuous_const).matrix_mul continuous_const).matrix_elem a b

theorem am_bm (N : Hom4 p φ c P y0) {r : ℝ} (r0 : 0 < r) (j : J) (y : S) : Am P y0 r j y * Bm' P y0 r j y = 1 := by
  unfold Am Bm'
  rw [show P j (1, y0) * Dg r * (P j (1, y))⁻¹ * (P j (1, y) * Dg r⁻¹ * (P j (1, y0))⁻¹) = P j (1, y0) * (Dg r * (((P j (1, y))⁻¹ * P j (1, y)) * Dg r⁻¹)) * (P j (1, y0))⁻¹ by simp only [Matrix.mul_assoc],
    nonsing_inv_mul _ (N.un j y), Matrix.one_mul, dg_mul, mul_inv_cancel₀ r0.ne', dg_one, Matrix.mul_one, mul_nonsing_inv _ (N.un j y0)]

theorem bm_am (N : Hom4 p φ c P y0) {r : ℝ} (r0 : 0 < r) (j : J) (y : S) : Bm' P y0 r j y * Am P y0 r j y = 1 := mul_eq_one_comm.1 (am_bm N r0 j y)

theorem ph_am (C : Cfg p m Z φ a c) (N : Hom4 p φ c P y0) (r : ℝ) (j : J) (y : S) : φ j y0 ᵥ* Am P y0 r j y = φ j y := by
  unfold Am
  rw [← vecMul_vecMul, ← vecMul_vecMul, N.ph C, dg_e, ← N.ph C j y, vecMul_vecMul, mul_nonsing_inv _ (N.un j y), vecMul_one]

theorem am_c (N : Hom4 p φ c P y0) (r : ℝ) (j : J) (y : S) : Am P y0 r j y *ᵥ c j y = c j y0 := by
  unfold Am
  rw [← N.c1' j y, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ (N.un j y), Matrix.mul_one, ← mulVec_mulVec, dg_e', N.c1']

/-- the small copy is the linear image -/
theorem sm_am (C : Cfg p m Z φ a c) (N : Hom4 p φ c P y0) (r : ℝ) (y : S) (j : J) (v : U j) : sm p c P y0 r y j v = Am P y0 r j y *ᵥ p y j v := by
  set w := (P j (1, y))⁻¹ *ᵥ p y j v with hw
  have e : P j (1, y) *ᵥ w = p y j v := by rw [hw, mulVec_mulVec, mul_nonsing_inv _ (N.un j y), one_mulVec]
  have w0 : w 0 = 1 := by
    have := C.one y j v
    rw [← e, dotProduct_mulVec, N.ph C, single_one_dotProduct] at this; exact this
  have h : hc p c r y j v = P j (1, y) *ᵥ (Dg r *ᵥ w) := by
    unfold hc; rw [← dg_eq w0, mulVec_add, mulVec_smul, mulVec_sub, e, N.c1']
  unfold sm Am
  rw [h, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ (N.un j y), Matrix.mul_one, mulVec_mulVec]
  exact mulVec_mulVec _ _ _

/-- the image of the box, made larger by the factor s -/
theorem bx_am (N : Hom4 p φ c P y0) (r s : ℝ) (j : J) (y : S) (b : Fin 3 → Bool) : c j y0 + s • (Am P y0 r j y *ᵥ bx (P j (1, y)) b - c j y0) = (P j (1, y0) * Dg (s * r)) *ᵥ wb b := by
  have e : Am P y0 r j y *ᵥ bx (P j (1, y)) b = P j (1, y0) *ᵥ (Dg r *ᵥ wb b) := by
    show Am P y0 r j y *ᵥ (P j (1, y) *ᵥ wb b) = _
    unfold Am; rw [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ (N.un j y), Matrix.mul_one, mulVec_mulVec]
  have w0 : (Dg r *ᵥ wb b) 0 = 1 := by unfold Dg; rw [mulVec_diagonal]; simp [wb]
  rw [e, ← N.c1' j y0, ← mulVec_sub, ← mulVec_smul, ← mulVec_add, dg_eq w0, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, dg_mul]

/-- a centre is on the side phi_i < 1 of each other body -/
theorem Cfg.cl (C : Cfg p m Z φ a c) (y : S) {i j : J} (ij : i ≠ j) : φ i y ⬝ᵥ c j y < 1 := by
  obtain ⟨b, b0, hb⟩ := C.inC y j
  have s1 : ∑ v, b v = 1 := by
    have := C.oc y j
    rw [hb, dotProduct_sum] at this; rw [← this]
    exact Finset.sum_congr rfl fun v _ => by rw [dotProduct_smul, C.one, smul_eq_mul, mul_one]
  obtain ⟨v, -, hv⟩ : ∃ v ∈ Finset.univ, 0 < b v := by
    by_contra q; push Not at q
    have := Finset.sum_nonpos q; rw [s1] at this; exact absurd this (by norm_num)
  rw [hb, dotProduct_sum, ← s1]
  refine Finset.sum_lt_sum (fun v _ => ?_) ⟨v, Finset.mem_univ v, ?_⟩
  · rw [dotProduct_smul, smul_eq_mul]; exact mul_le_of_le_one_right (b0 v) (C.lt y i j ij v).le
  · rw [dotProduct_smul, smul_eq_mul]; exact mul_lt_of_lt_one_right hv (C.lt y i j ij v)

/-- THE SMALL COPIES ARE A CONFIGURATION, if they are on the right sides -/
theorem cfg_sm (C : Cfg p m Z φ a c) (N : Hom4 p φ c P y0) {r : ℝ} (r0 : 0 < r) (lt : ∀ y i j, i ≠ j → ∀ v, φ i y0 ⬝ᵥ sm p c P y0 r y j v < 1) :
    Cfg (sm p c P y0 r) (fun y j A => m y j A ᵥ* Bm' P y0 r j y) Z (fun j _ => φ j y0) (fun j _ => a j y0) fun j _ => c j y0 where
  fam j := by
    have e : (fun y => sm p c P y0 r y j) = fun y v => Am P y0 r j y *ᵥ p y j v := by funext y v; exact sm_am C N r y j v
    rw [e]
    exact ⟨fun y => pol_lin ((C.fam j).pol y) (mE _ _ (am_bm N r0 j y) (bm_am N r0 j y)) (fun q => q ᵥ* Bm' P y0 r j y) (mE_dot (bm_am N r0 j y)), fun y f w => by rw [mE_dot (bm_am N r0 j y)]; exact (C.fam j).tab y f w,
      fun w => cv_mul (am_ct N r j) ((C.fam j).xr w), fun f => cv_vmul (bm_ct N r j) ((C.fam j).lr f)⟩
  tri := C.tri
  fc _ _ := continuous_const
  ac _ := continuous_const
  cc _ _ := continuous_const
  one y j v := by rw [sm_am C N, dotProduct_mulVec, ph_am C N, C.one]
  lt := lt
  a0 _ := C.a0 y0
  az _ := C.az y0
  a1 _ := C.a1 y0
  oc _ := C.oc y0
  inn y j A := by rw [← am_c N r j y, mE_dot (bm_am N r0 j y)]; exact C.inn y j A
  bal _ := C.bal y0

end

/-- **SMALL COPIES AT THE CONSTANT PLACES HAVE AN EXTENSION** -/
theorem smallExt (hG : GrowOf) : SmallExt := by
  intro S _ _ _ J _ U Φ _ _ p m Z φ a c P y0 J2 C N
  classical
  -- (1) the constant core
  obtain ⟨K1, K10, hK1⟩ := big1 (ι := {q : J × J × (Fin 3 → Bool) // q.1 ≠ q.2.1}) (fun q => -(φ q.1.1 y0 ⬝ᵥ (P q.1.2.1 (1, y0) *ᵥ wb q.1.2.2 - c q.1.2.1 y0))) (fun q => 1 - φ q.1.1 y0 ⬝ᵥ c q.1.2.1 y0) fun q => sub_pos.2 (C.cl y0 q.2)
  set ρ := K1⁻¹ with hρ
  have ρ0 : 0 < ρ := inv_pos.2 K10
  have core : ExtM (Cn S) (lf (fun j _ => φ j y0) fun j _ => a j y0) fun _ j s => up 1 ((P j (1, y0) * Dg ρ) *ᵥ wb s) := by
    refine core_ext J2 (C.a0 y0) (fun j => ?_) (fun j => by rw [← vecMul_vecMul, N.ph C, dg_e]) fun i j ij s => ?_
    · rw [Matrix.det_mul]; refine mul_ne_zero (N.dt j _) ?_
      unfold Dg; rw [det_diagonal, Fin.prod_univ_succ]; simp [ρ0.ne']
    · rw [← mulVec_mulVec, ← dg_eq (by simp [wb]), mulVec_add, mulVec_smul, mulVec_sub, N.c1', dotProduct_add, dotProduct_smul, smul_eq_mul]
      have h := mul_pos ρ0 (hK1 ⟨(i, j, s), ij⟩)
      have k : ρ * K1 = 1 := inv_mul_cancel₀ K10.ne'
      have e : ρ * (-(φ i y0 ⬝ᵥ (P j (1, y0) *ᵥ wb s - c j y0)) + K1 * (1 - φ i y0 ⬝ᵥ c j y0)) = 1 - φ i y0 ⬝ᵥ c j y0 - ρ * (φ i y0 ⬝ᵥ (P j (1, y0) *ᵥ wb s - c j y0)) := by linear_combination (1 - φ i y0 ⬝ᵥ c j y0) * k
      rw [e] at h; linarith
  -- (1') the sides of the small copies
  obtain ⟨K2, K20, hK2⟩ := bigK (S := S) (ι := {q : J × Σ j, U j // q.1 ≠ q.2.1}) (a := fun y q => -(φ q.1.1 y0 ⬝ᵥ (Am P y0 1 q.1.2.1 y *ᵥ p y q.1.2.1 q.1.2.2 - c q.1.2.1 y0))) (b := fun _ q => 1 - φ q.1.1 y0 ⬝ᵥ c q.1.2.1 y0)
    (fun q => Continuous.neg (CV.dot (cnF S) (fun _ => continuous_const) (CV.sub (cnF S) (cv_mul (am_ct N 1 _) ((C.fam q.1.2.1).xr q.1.2.2)) fun _ => continuous_const))) (fun q => continuous_const) fun _ q => sub_pos.2 (C.cl y0 q.2)
  have side : ∀ r, 0 < r → r ≤ K2⁻¹ → ∀ y i j, i ≠ j → ∀ v, φ i y0 ⬝ᵥ sm p c P y0 r y j v < 1 := fun r r0 hr y i j ij v => by
    have h := mul_pos r0 (hK2 r⁻¹ ((le_inv_comm₀ r0 K20).1 hr) y ⟨(i, ⟨j, v⟩), ij⟩)
    have k : r * r⁻¹ = 1 := mul_inv_cancel₀ r0.ne'
    have e : sm p c P y0 r y j v = c j y0 + r • (Am P y0 1 j y *ᵥ p y j v - c j y0) := by
      have := sm_hc N 1 r y j v
      rw [mul_one] at this; rw [this, ← sm_am C N]; rfl
    rw [e, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have e' : r * (-(φ i y0 ⬝ᵥ (Am P y0 1 j y *ᵥ p y j v - c j y0)) + r⁻¹ * (1 - φ i y0 ⬝ᵥ c j y0)) = 1 - φ i y0 ⬝ᵥ c j y0 - r * (φ i y0 ⬝ᵥ (Am P y0 1 j y *ᵥ p y j v - c j y0)) := by linear_combination (1 - φ i y0 ⬝ᵥ c j y0) * k
    have h' : 0 < r * (-(φ i y0 ⬝ᵥ (Am P y0 1 j y *ᵥ p y j v - c j y0)) + r⁻¹ * (1 - φ i y0 ⬝ᵥ c j y0)) := h
    rw [e'] at h'; linarith
  -- (2) the slabs
  have hx : ∀ j y b, φ j y ⬝ᵥ bx (P j (1, y)) b = 1 := fun j y b => by
    show φ j y ⬝ᵥ P j (1, y) *ᵥ wb b = 1; rw [dotProduct_mulVec, N.ph C, single_one_dotProduct]; rfl
  have T : ∀ j, ∃ K : ℝ, 0 < K ∧ ∀ s r, 0 < r → 0 < s → K ≤ s - 1 → SlabM (fun _ : S => φ j y0) (fun y v => sm p c P y0 r y j v) fun _ b => (P j (1, y0) * Dg (s * r)) *ᵥ wb b := fun j => by
    obtain ⟨W, Ψ, _, _, x, l, Y, e, e', f0, f1, Q⟩ := N.sl j
    obtain ⟨K, K0, hK⟩ := bigK (S := S) (ι := {f : Ψ // f ≠ f1}) (a := fun y f => l y f.1 ⬝ᵥ up 1 0) (b := fun y f => l y f.1 ⬝ᵥ up 1 (c j y))
      (fun f => CV.dot (cnF S) (Q.fam.lr f.1) fun _ => continuous_const) (fun f => CV.dot (cnF S) (Q.fam.lr f.1) (CV.up continuous_const (C.cc j))) fun y f => by rw [← N.c1' j y]; exact box_pos Q (hx j) y f.1 f.2
    refine ⟨K, K0, fun s r r0 s0 hs => ?_⟩
    have G := slab_grow Q (hx j) (am_ct N r j) (bm_ct N r j) (am_bm N r0 j) (bm_am N r0 j) (ph_am C N r j) (am_c N r j) (fun y => C.oc y j) s0 fun y f n0 n1 => hK (s - 1) hs y ⟨f, n1⟩
    have e1 : (fun y v => Am P y0 r j y *ᵥ p y j v) = fun y v => sm p c P y0 r y j v := by funext y v; exact (sm_am C N r y j v).symm
    have e2 : (fun y b => c j y0 + s • (Am P y0 r j y *ᵥ bx (P j (1, y)) b - c j y0)) = fun _ b => (P j (1, y0) * Dg (s * r)) *ᵥ wb b := by funext y b; exact bx_am N r s j y b
    rw [e1, e2] at G; exact G
  choose K K0 hK using T
  set s0 := 1 + ∑ j, K j with hs0
  have s00 : 0 < s0 := by have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (K0 j).le; linarith
  refine ⟨min (ρ / s0) K2⁻¹, lt_min (div_pos ρ0 s00) (inv_pos.2 K20), fun r r0 hr => ⟨⟨_, cfg_sm C N r0 (side r r0 (hr.trans (min_le_right _ _)))⟩, ?_⟩⟩
  -- (3) the change of the facets
  have r1 : s0 ≤ ρ / r := by
    have := hr.trans (min_le_left _ _)
    rw [le_div_iff₀ s00] at this
    rw [le_div_iff₀ r0]; linarith
  refine growStep S (Cn S) (cnF S) J J2 U (fun _ => Fin 3 → Bool) _ _ _ core fun j => ?_
  have G := hK j (ρ / r) r r0 (div_pos ρ0 r0) (by have := Finset.single_le_sum (fun j _ => (K0 j).le) (Finset.mem_univ j); linarith)
  rw [div_mul_cancel₀ _ r0.ne'] at G
  have R := hG S (U j) (Fin 3 → Bool) (fun _ => φ j y0) (fun _ => a j y0) _ _ (fun _ => continuous_const) continuous_const (fun _ => C.a0 y0 j) (fun y v => (by rw [sm_am C N, dotProduct_mulVec, ph_am C N, C.one])) (fun y b => (by
    rw [dotProduct_mulVec, ← vecMul_vecMul, N.ph C, dg_e, single_one_dotProduct]; rfl)) G
  have e : (fun y : S => sgm fun i => lf (fun j _ => φ j y0) (fun j _ => a j y0) i y) = fun _ => up 1 0 := by
    funext y
    have h : ∀ i, lf (fun j _ => φ j y0) (fun j _ => a j y0) i y = up (a i y0) (-(a i y0 • φ i y0)) := fun i => by unfold lf; rw [up_smul, mul_one, smul_neg]
    have h0 := C.a1 y0; have h1 := C.az y0
    show ∑ i, _ = _
    simp only [h]
    rw [← up_eta (∑ i, _)]
    congr 1
    · rw [Finset.sum_apply]; simpa using h0
    · rw [← neg_zero, ← h1, ← Finset.sum_neg_distrib]
      funext k; show (∑ i : J, up (a i y0) (-(a i y0 • φ i y0))) k.succ = _
      rw [Finset.sum_apply, Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ => rfl
  rw [e]; exact R

end PT4.Jq
