/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJointAll.FrameChoice
public import Library.TwoPolygonsJointAll.CompactSteps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

Compact S: null-homotopic implies semialgebraically null-homotopic.
(1) `near_hom`: apply the process of Gram and Schmidt to (1 - t) A + t B; near SO(3) the vector product of the first two columns is not 0; the process uses sums, products, inverses and square roots, so it stays in the class, and it does not change a matrix of SO(3).
(2) CompactSteps gives finitely many small steps from 1 to M near polynomials over Q; ExplSO puts explicit maps to SO(3) near them; join neighbours by (1) and concatenate (`nullS_cat`).
(3) `frameExpl` gives explicit forms, frames and frame map; the centres c_1, c_2 are columns of the inverse of the matrix (B_1; l_1; l_2), (B_2; l_1; l_2), so they are explicit also.

Notes on the statements. No cited theorem.

=== STATEMENTS
* nullS_compact : Compact S: null-homotopic implies semialgebraically null-homotopic.
* near_hom : Two maps to SO(3) in the class of the continuous definable functions that differ by less than d in each entry are joined by a definable homotopy.
-/

/-! # Two polygons joint all: compact same

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jg

open PT4.Jc

open PT4.Jo

section cls

variable {S : Type} {F : Set (S → ℝ)}

theorem c_sub (hF : FunCls F) {f f' : S → ℝ} (h : f ∈ F) (h' : f' ∈ F) : (fun y => f y - f' y) ∈ F :=
  PT4.Jl.mem_congr (hF.add _ h _ (hF.mul _ (hF.con (-1) isAlgebraic_one.neg) _ h')) fun y => by ring

theorem c_nm (hF : FunCls F) {a : S → Fin 3 → ℝ} (h : ∀ i, (fun y => a y i) ∈ F) (h0 : ∀ y, a y ≠ 0) (i : Fin 3) : (fun y => nm (a y) i) ∈ F := by
  have q : (fun y => nq (a y)) ∈ F := hF.add _ (hF.add _ (hF.mul _ (h 0) _ (h 0)) _ (hF.mul _ (h 1) _ (h 1))) _ (hF.mul _ (h 2) _ (h 2))
  exact hF.mul _ (hF.inv _ (hF.sqrt _ q fun y => nq_pos (h0 y)) fun y => (Real.sqrt_pos.2 (nq_pos (h0 y))).ne') _ (h i)

theorem c_cr (hF : FunCls F) {a b : S → Fin 3 → ℝ} (h : ∀ i, (fun y => a y i) ∈ F) (h' : ∀ i, (fun y => b y i) ∈ F) (i : Fin 3) : (fun y => cr (a y) (b y) i) ∈ F := by
  fin_cases i
  · exact c_sub hF (hF.mul _ (h 1) _ (h' 2)) (hF.mul _ (h 2) _ (h' 1))
  · exact c_sub hF (hF.mul _ (h 2) _ (h' 0)) (hF.mul _ (h 0) _ (h' 2))
  · exact c_sub hF (hF.mul _ (h 0) _ (h' 1)) (hF.mul _ (h 1) _ (h' 0))

theorem c_gs (hF : FunCls F) {a b : S → Fin 3 → ℝ} (h : ∀ i, (fun y => a y i) ∈ F) (h' : ∀ i, (fun y => b y i) ∈ F) (h0 : ∀ y, cr (a y) (b y) ≠ 0) (i j : Fin 3) : (fun y => gs (a y) (b y) i j) ∈ F := by
  have u := c_nm hF h fun y => cr_ne (h0 y)
  have v := c_nm hF (c_cr hF h h') h0
  fin_cases i <;> fin_cases j
  · exact u 0
  · exact c_sub hF (hF.mul _ (v 1) _ (u 2)) (hF.mul _ (v 2) _ (u 1))
  · exact v 0
  · exact u 1
  · exact c_sub hF (hF.mul _ (v 2) _ (u 0)) (hF.mul _ (v 0) _ (u 2))
  · exact v 1
  · exact u 2
  · exact c_sub hF (hF.mul _ (v 0) _ (u 1)) (hF.mul _ (v 1) _ (u 0))
  · exact v 2

end cls

/-- near maps are joined in the class -/
theorem near_hom : ∃ d : ℝ, 0 < d ∧ ∀ {k : Type} {S : Set (k → ℝ)} (A B : S → SO3), EntM (CD S) A → EntM (CD S) B → (∀ y, NearM d (B y).1 (A y).1) →
    ∃ Q : unitInterval × S → SO3, EntM (CDT S) Q ∧ (∀ y, Q (0, y) = A y) ∧ ∀ y, Q (1, y) = B y := by
  obtain ⟨d', d0', h'⟩ := unif (fun A : F33 => cr (c0 A) (c1 A)) (fun A _ => ct_cr.continuousAt) (e := 1 / 2) (by norm_num)
  refine ⟨d', d0', fun {k S} A B hA hB hn => ?_⟩
  have hG := cdt_cls S
  let X : unitInterval × S → F33 := fun x i j => (A x.2).1 i j + x.1.1 * ((B x.2).1 i j - (A x.2).1 i j)
  have hX : ∀ i j, (fun x => X x i j) ∈ CDT S := fun i j =>
    hG.add _ (cdt_snd (hA i j)) _ (hG.mul _ ⟨continuous_subtype_val.comp continuous_fst, _, DF.crd (.inr ()), fun _ => rfl⟩ _ (c_sub hG (cdt_snd (hB i j)) (cdt_snd (hA i j))))
  have near : ∀ x, NearM d' (X x) (A x.2).1 := fun x i j => by
    simp only [X]; rw [add_sub_cancel_left, abs_mul, abs_of_nonneg x.1.2.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) x.1.2.2).trans_lt (hn x.2 i j)
  have ne : ∀ x, cr (c0 (X x)) (c1 (X x)) ≠ 0 := fun x h0 => by
    have a := h' (X x) (A x.2) (near x)
    simp only [h0, col2] at a
    rw [dist_pi_lt_iff (by norm_num)] at a
    have n2 := (dots (A x.2) 2 2).trans (Matrix.one_apply_eq _)
    have b : ∀ i, (A x.2).1 i 2 * (A x.2).1 i 2 < 1 / 4 := fun i => by
      have := a i
      rw [Real.dist_eq, Pi.zero_apply, sub_zero, abs_lt] at this
      nlinarith [this.1, this.2]
    linarith [b 0, b 1, b 2]
  refine ⟨fun x => ⟨gg (X x), gs_mem (ne x)⟩, fun i j => c_gs hG (fun i => hX i 0) (fun i => hX i 1) ne i j, fun y => Subtype.ext ?_, fun y => Subtype.ext ?_⟩
  · have : X (0, y) = (A y).1 := by funext i j; simp [X]
    show gg (X (0, y)) = _
    rw [this]; exact gg_fix _
  · have : X (1, y) = (B y).1 := by funext i j; simp [X]
    show gg (X (1, y)) = _
    rw [this]; exact gg_fix _

end PT4.Jg

namespace PT4.Jc

open PT4.Dm PT4.Fp

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)}

theorem reg_poly (p : MvPolynomial s ℚ) : Reg E H fun y => MvPolynomial.aeval y.1 p := ⟨p, 1, fun y => by simp [ev]⟩

theorem nullS_const (hS : Dn fun y => y ∈ Basic E H) (c : SO3) (hc : ∀ i j, IsAlgebraic ℚ (c.1 i j)) (M : C(Basic E H, SO3)) (h : ∀ y, M y = c) : NullS M :=
  (nullS_iff hS).2 ⟨c, fun _ => c, fun i j => (cdt_cls _).con _ (hc i j), fun _ => rfl, fun y => (h y).symm⟩

theorem one_alg (i j : Fin 3) : IsAlgebraic ℚ ((1 : SO3).1 i j) := by
  show IsAlgebraic ℚ ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
  rw [Matrix.one_apply]; split_ifs; exacts [isAlgebraic_one, isAlgebraic_zero]

/-- (N) implies (SN) for one map over a compact S -/
theorem nullS_compact [Fintype s] (hc : IsCompact (Basic E H)) (M : C(Basic E H, SO3)) (hM : ∀ i j, Expl E H fun y => (M y).1 i j) (hN : M.Nullhomotopic) : NullS M := by
  classical
  obtain ⟨d, d0, hd⟩ := PT4.Jg.near_hom
  obtain ⟨d2, d20, hx⟩ := PT4.Jg.explSO (d / 4) (by linarith)
  obtain ⟨m, R, p, r0, rm, rs, rp⟩ := PT4.Jg.compactSteps s _ hc M hN (min (d / 4) d2) (lt_min (by linarith) d20)
  have ex : ∀ k, ∃ Q' : Basic E H → SO3, (∀ i j, Expl E H fun y => (Q' y).1 i j) ∧ ∀ y, NearM (d / 4) (Q' y).1 (R k y).1 := fun k =>
    hx s E H (fun y i j => MvPolynomial.aeval y.1 (p k i j)) (R k) (fun i j => .reg (reg_poly _)) fun y i j => (rp k y i j).trans_le (min_le_right _ _)
  choose Q q1 q2 using ex
  let T : ℕ → Basic E H → SO3 := fun k => if k = 0 then fun _ => 1 else if k = m then M else Q k
  have T0 : T 0 = fun _ => 1 := ite_eq_left rfl
  have Tm : ∀ y, T m y = M y := fun y => by
    by_cases h : m = 0
    · rw [h, T0, ← rm, h]; exact (r0 y).symm
    · simp [T, h]
  have z : ∀ M : SO3, NearM (d / 4) M.1 M.1 := fun M i j => by rw [sub_self, abs_zero]; linarith
  have Te : ∀ k, (∀ i j, Expl E H fun y => (T k y).1 i j) ∧ ∀ y, NearM (d / 4) (T k y).1 (R k y).1 := fun k => by
    by_cases h : k = 0
    · subst h; rw [T0]; exact ⟨fun i j => .con (one_alg i j), fun y => by rw [r0]; exact z _⟩
    · by_cases h' : k = m
      · have : T k = M := by simp [T, h, h']; intro q; exact absurd (h'.trans q) h
        rw [this]; exact ⟨hM, fun y => by rw [h', rm]; exact z _⟩
      · have : T k = Q k := by simp [T, h, h']
        rw [this]; exact ⟨q1 k, q2 k⟩
  have cT : ∀ k, Continuous (T k) := fun k => PT4.Jl.ent_cont fun i j => PT4.Jl.expl_cont ((Te k).1 i j)
  have hS := basic_dn E H
  have key : ∀ k ≤ m, NullS (⟨T k, cT k⟩ : C(Basic E H, SO3)) := by
    intro k
    induction k with
    | zero => exact fun _ => nullS_const hS 1 one_alg _ fun y => congrFun T0 y
    | succ k ih =>
      intro hk
      obtain ⟨Q, a, b, c⟩ := hd (T k) (T (k + 1)) (fun i j => expl_cd ((Te k).1 i j)) (fun i j => expl_cd ((Te (k + 1)).1 i j)) fun y i j => by
        have a1 := (Te (k + 1)).2 y i j
        have a2 := (rs k hk y i j).trans_le (min_le_left _ _)
        have a3 := (Te k).2 y i j
        rw [abs_sub_comm] at a2 a3
        have := near_tri (near_tri a1 a2) a3
        linarith
      exact nullS_cat hS (ih (by omega)) a b c
  have := key m le_rfl
  have e : (⟨T m, cT m⟩ : C(Basic E H, SO3)) = M := ContinuousMap.ext Tm
  rwa [e] at this

end PT4.Jc
