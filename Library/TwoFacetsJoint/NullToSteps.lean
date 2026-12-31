/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.FrameMapDefs
public import Library.TwoPolygonsJointAll.LayerFamily
public import Library.TwoPolygonsJointAll.CompactSteps
public import Library.TwoPolygonsJointAll.Approximation
public import Library.TwoPolygonsJointAll.Models
public import Library.TwoPolygonsJointAll.CompactSame

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
A null-homotopic explicit map into GL_3(R) is a finite product of explicit steps, S not compact.
a, b, c = the columns of M, u = a/|a|, n = (a x b)/|a x b|, R = (u, n x u, n). Then R^T M has the first column (|a|, 0, 0), and its (1,1) entry is |a x b|/|a|. So N = D N' with D = diag(1, 1, sign det M), and N' has positive leading minors. The sign is that of the constant end K, for all y, because det H has no zero on the path [0,1] x {y}. The same formula R(H) is a semialgebraic homotopy in SO(3) from the constant R(K) to R(M). So R(M) is a finite product of explicit steps near 1 in SO(3), and a matrix near 1 has positive leading minors.

Notes on the statements. No bound on M or H, no compactness, no cited theorem.

=== STATEMENTS
* eprod_ns, eprod_null, gs_split, eprod_so : A null-homotopic explicit map into GL_3(R) is a finite product of explicit steps, S not compact.
* null_sign : The determinant has the sign of the constant end
-/

/-! # Two facets joint: null to steps

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jf

open PT4.Jc

open PT4.Jo PT4.Dm PT4.Fp PT4.Jl unitInterval

/-- the two first columns -/
def q0 (M : M3) : Fin 3 → ℝ := fun i => M i 0

def q1 (M : M3) : Fin 3 → ℝ := fun i => M i 1

theorem det_cr (M : M3) : M.det = cr (q0 M) (q1 M) 0 * M 0 2 + cr (q0 M) (q1 M) 1 * M 1 2 + cr (q0 M) (q1 M) 2 * M 2 2 := by
  simp [det_fin_three, cr, q0, q1]; ring

theorem cr_q {M : M3} (h : M.det ≠ 0) : cr (q0 M) (q1 M) ≠ 0 := fun e => h (by rw [det_cr, e]; simp)

noncomputable def Rg (M : M3) : M3 := gs (q0 M) (q1 M)

theorem gs_split {M : M3} (h : M.det ≠ 0) {ρ : ℝ} (hs : 0 < ρ * M.det) : M = Rg M * ((Rg M)ᵀ * M) ∧ LMin (diagonal ![1, 1, ρ] * ((Rg M)ᵀ * M)) := by
  have mem := gs_mem (cr_q h)
  have o : Rg M * (Rg M)ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 mem.1
  have d1 : (Rg M).det = 1 := mem.2
  refine ⟨by rw [← Matrix.mul_assoc, o, Matrix.one_mul], ?_⟩
  have p1 := nq_pos (cr_ne (cr_q h))
  have p2 := nq_pos (cr_q h)
  have a1 := inv_pos.2 (Real.sqrt_pos.2 p1)
  have a2 := inv_pos.2 (Real.sqrt_pos.2 p2)
  have key : ∀ α β : ℝ, let R : M3 := Jo.fr3 (fun i => α * q0 M i) (fun i => β * Jo.cr (q0 M) (q1 M) i)
      (Rᵀ * M) 0 0 = α * nq (q0 M) ∧ (Rᵀ * M) 1 0 = 0 ∧ (Rᵀ * M) 1 1 = α * β * nq (Jo.cr (q0 M) (q1 M)) := fun α β => by
    refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_three, Jo.fr3, Jo.cr, nq, q0, q1] <;> ring
  obtain ⟨R00, R10, R11⟩ : _ ∧ ((Rg M)ᵀ * M) 1 0 = 0 ∧ _ := key (Real.sqrt (nq (q0 M)))⁻¹ (Real.sqrt (nq (Jo.cr (q0 M) (q1 M))))⁻¹
  replace R00 : ((Rg M)ᵀ * M) 0 0 = _ := R00
  replace R11 : ((Rg M)ᵀ * M) 1 1 = _ := R11
  refine ⟨?_, ?_, ?_⟩
  · rw [diagonal_mul, R00]; simpa using mul_pos a1 p1
  · simp only [diagonal_mul, R00, R10, R11]
    simpa using mul_pos (mul_pos a1 p1) (mul_pos (mul_pos a1 a2) p2)
  · rw [Matrix.det_mul, Matrix.det_mul, det_transpose, d1, det_diagonal]; simpa [Fin.prod_univ_three] using hs

theorem lmin_nhds : {A : SO3 | LMin A.1} ∈ 𝓝 (1 : SO3) := by
  have c : ∀ i j, Continuous fun A : SO3 => A.1 i j := ent_c
  refine IsOpen.mem_nhds ?_ (by constructor <;> simp)
  exact (isOpen_lt continuous_const (c 0 0)).inter ((isOpen_lt continuous_const (((c 0 0).mul (c 1 1)).sub ((c 0 1).mul (c 1 0)))).inter (isOpen_lt continuous_const continuous_subtype_val.matrix_det))

theorem inv_ent (A : SO3) (i j : Fin 3) : (A⁻¹).1 i j = A.1 j i := by
  have : (A⁻¹).1 = star A.1 := rfl
  rw [this, star_apply]; rfl

variable {S : Type} {F : Set (S → ℝ)}

/-- explicit small steps in SO(3) are explicit steps -/
theorem eprod_so (hF : FunCls F) {M : S → SO3} (h : Sm F M) : EProd F fun y => (M y).1 := by
  obtain ⟨m, R, r1, r2, r3, r4⟩ := h _ lmin_nhds
  have key : ∀ k ≤ m, EProd F fun y => (R k y).1 := fun k => by
    induction k with
    | zero => intro _; simpa [r2] using EProd.one (F := F)
    | succ k ih =>
      intro hk
      have st : EProd F fun y => ((R k y)⁻¹ * R (k + 1) y).1 := eprod_lu hF (fun i j => by
        have e : (fun y => ((R k y)⁻¹ * R (k + 1) y).1 i j) = fun y => (R k y).1 0 i * (R (k + 1) y).1 0 j + (R k y).1 1 i * (R (k + 1) y).1 1 j + (R k y).1 2 i * (R (k + 1) y).1 2 j := funext fun y => by
          show ((R k y)⁻¹.1 * (R (k + 1) y).1) i j = _
          simp only [Matrix.mul_apply, Fin.sum_univ_three, inv_ent]
        rw [e]
        exact hF.add _ (hF.add _ (hF.mul _ (r1 k (by omega) 0 i) _ (r1 _ hk 0 j)) _ (hF.mul _ (r1 k (by omega) 1 i) _ (r1 _ hk 1 j))) _ (hF.mul _ (r1 k (by omega) 2 i) _ (r1 _ hk 2 j))) fun y => r4 k (by omega) y
      have := (ih (by omega)).mul st
      have e : (fun y => (R k y).1 * ((R k y)⁻¹ * R (k + 1) y).1) = fun y => (R (k + 1) y).1 := funext fun y => by
        show (R k y * ((R k y)⁻¹ * R (k + 1) y)).1 = _
        rw [mul_inv_cancel_left]
      rwa [e] at this
  have := key m le_rfl
  simpa only [r3] using this

/-- the determinant has the sign of the constant end -/
theorem null_sign [TopologicalSpace S] {G : Set (I × S → ℝ)} (hc : ∀ f ∈ G, Continuous f) {M : S → M3} {K : M3} {H : I × S → M3} (h1 : ∀ i j, (fun x => H x i j) ∈ G) (h2 : ∀ x, (H x).det ≠ 0) (h3 : ∀ y, H (0, y) = K) (h4 : ∀ y, H (1, y) = M y) (y : S) :
    0 < K.det * (M y).det := by
  have c : Continuous H := continuous_matrix fun i j => hc _ (h1 i j)
  have cd : Continuous fun t : I => K.det * (H (t, y)).det := continuous_const.mul (c.comp (by fun_prop : Continuous fun t : I => (t, y))).matrix_det
  have k0 : K.det ≠ 0 := by rw [← h3 y]; exact h2 _
  have o := (isPreconnected_range cd).ordConnected
  by_contra q; push Not at q
  obtain ⟨t, ht⟩ := o.out ⟨1, rfl⟩ ⟨0, rfl⟩ (show (0:ℝ) ∈ Set.Icc _ _ from ⟨by simpa only [h4] using q, by simp only [h3]; exact mul_self_nonneg _⟩)
  exact (mul_ne_zero k0 (h2 (t, y))) ht

theorem c_rg (hF : FunCls F) {M : S → M3} (h : ∀ i j, (fun y => M y i j) ∈ F) (h0 : ∀ y, (M y).det ≠ 0) (i j : Fin 3) : (fun y => Rg (M y) i j) ∈ F :=
  PT4.Jg.c_gs hF (a := fun y => q0 (M y)) (b := fun y => q1 (M y)) (fun i => h i 0) (fun i => h i 1) (fun y => cr_q (h0 y)) i j

/-- explicit steps from a semialgebraic null-homotopy of the Gram-Schmidt part only -/
theorem eprod_ns {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} [ne : Nonempty (Basic E H)] (cl : IsClosed (Basic E H)) {M : Basic E H → M3} (hM : ∀ i j, Expl E H fun y => M y i j) (h0 : ∀ y, (M y).det ≠ 0) {κ : ℝ} (k0 : κ ≠ 0) (sg : ∀ y, 0 < κ * (M y).det)
    (NR : ∀ R : C(Basic E H, SO3), (∀ y, (R y).1 = Rg (M y)) → NullS R) : EProd {f | Expl E H f} M := by
  have hF := PT4.Jl.expl_cls E H
  obtain ⟨ρ, sa, s0, ss, sp⟩ : ∃ ρ : ℝ, IsAlgebraic ℚ ρ ∧ ρ ≠ 0 ∧ ρ * ρ = 1 ∧ 0 < ρ * κ := by
    rcases lt_or_gt_of_ne k0 with k | k
    · exact ⟨-1, isAlgebraic_one.neg, by norm_num, by norm_num, by linarith⟩
    · exact ⟨1, isAlgebraic_one, by norm_num, by norm_num, by linarith⟩
  have sM : ∀ y, 0 < ρ * (M y).det := fun y => by
    have := mul_pos sp (sg y)
    by_contra q; push Not at q
    nlinarith [mul_nonneg (mul_self_nonneg κ) (neg_nonneg.2 q)]
  have eR := c_rg hF hM h0
  let R : C(Basic E H, SO3) := ⟨fun y => ⟨Rg (M y), gs_mem (cr_q (h0 y))⟩, ent_cont fun i j => expl_cont (eR i j)⟩
  have P1 : EProd {f | Expl E H f} fun y => Rg (M y) := eprod_so hF (M := R) (sm_of PT4.Jg.stepU PT4.Jg.explSO PT4.Jg.compactSteps PT4.Jx.approx cl R eR (NR R fun _ => rfl))
  have P2 : EProd {f | Expl E H f} fun y => diagonal ![1, 1, ρ] * ((Rg (M y))ᵀ * M y) := by
    refine eprod_lu hF (fun i j => ?_) fun y => (gs_split (h0 y) (sM y)).2
    have a : ![1, 1, ρ] i ∈ {a : ℝ | IsAlgebraic ℚ a} := by fin_cases i; exacts [isAlgebraic_one, isAlgebraic_one, sa]
    have e : (fun y => (diagonal ![1, 1, ρ] * ((Rg (M y))ᵀ * M y)) i j) = fun y => ![1, 1, ρ] i * (Rg (M y) 0 i * M y 0 j + Rg (M y) 1 i * M y 1 j + Rg (M y) 2 i * M y 2 j) := funext fun y => by
      rw [diagonal_mul, Matrix.mul_apply, Fin.sum_univ_three]; rfl
    rw [e]
    exact hF.mul _ (hF.con _ a) _ (hF.add _ (hF.add _ (hF.mul _ (eR 0 i) _ (hM 0 j)) _ (hF.mul _ (eR 1 i) _ (hM 1 j))) _ (hF.mul _ (eR 2 i) _ (hM 2 j)))
  have dd : diagonal ![1, 1, ρ] * diagonal ![1, 1, ρ] = (1 : M3) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; fin_cases i <;> simp [ss]
  have D := (P1.con (diagonal ![1, 1, ρ]) (fun i j => by
    rw [diagonal_apply]; split_ifs
    · fin_cases i; exacts [isAlgebraic_one, isAlgebraic_one, sa]
    · exact isAlgebraic_zero) (by rw [det_diagonal]; simpa [Fin.prod_univ_three] using s0)).mul P2
  convert D using 1
  funext y
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal ![1, 1, ρ]), dd, Matrix.one_mul]
  exact (gs_split (h0 y) (sM y)).1

/-- NULL-HOMOTOPIC IMPLIES EXPLICIT STEPS, S closed, not compact -/
theorem eprod_null {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} [ne : Nonempty (Basic E H)] (cl : IsClosed (Basic E H)) {M : Basic E H → M3} (hM : ∀ i j, Expl E H fun y => M y i j) (h0 : ∀ y, (M y).det ≠ 0) (N : NullG (CDT (Basic E H)) M) :
    EProd {f | Expl E H f} M := by
  obtain ⟨K, Ho, h1, h2, h3, h4⟩ := N
  have k0 : K.det ≠ 0 := by rw [← h3 (Classical.arbitrary _)]; exact h2 _
  refine eprod_ns cl hM h0 k0 (null_sign (G := CDT (Basic E H)) (fun f hf => And.left hf) h1 h2 h3 h4) fun R hR => ?_
  exact (nullS_iff (basic_dn E H)).2 ⟨⟨Rg K, gs_mem (cr_q k0)⟩, fun x => ⟨Rg (Ho x), gs_mem (cr_q (h2 x))⟩, c_rg (cdt_cls _) h1 h2, fun y => Subtype.ext (congrArg Rg (h3 y)), fun y => Subtype.ext ((congrArg Rg (h4 y)).trans (hR y).symm)⟩

end PT4.Jf
