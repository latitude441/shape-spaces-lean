/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.StartChart

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The chart of `Start`, over S.

The continuity of each of these in y is that of the coordinates of a regular matrix and of its inverse.

Notes on the statements. The definitions with no change. No cited theorem.

=== STATEMENTS
* Dq, aq, fq, cq, col, chart_fam, chart_back : The chart of `Start`, over S.
* lin : a linear change of the space and factors at the vertices
-/

/-! # Facets joint compact: start chart over

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Jq

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp unitInterval

section pt

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}

noncomputable def Dq (l : J → EV 5) (g : ∀ j, V j → EV 5) (a b c d : ∀ j, V j) (j0 j : J) (v : V j) : EV 4 := tl (pM l g) (mM l g a b c d j0) (nr (sgm l) (g j) v)

noncomputable def aq (l : J → EV 5) (g : ∀ j, V j → EV 5) (j : J) : ℝ := l j ⬝ᵥ pM l g

noncomputable def fq (l : J → EV 5) (g : ∀ j, V j → EV 5) (a b c d : ∀ j, V j) (j0 j : J) : EV 4 := (-(aq l g j)⁻¹) • fun i => l j ⬝ᵥ mM l g a b c d j0 i

noncomputable def cq (l : J → EV 5) (g : ∀ j, V j → EV 5) (a b c d : ∀ j, V j) (j0 j : J) : EV 4 := tl (pM l g) (mM l g a b c d j0) (ctr l g j)

variable {l : J → EV 5} {g : ∀ j, V j → EV 5} (P : PosM g l) (J2 : 2 ≤ Fintype.card J) [nV : ∀ j, Nonempty (V j)] {a b c d : ∀ j, V j} {j0 : J}
  (hB : (Bm (pM l g) (mM l g a b c d j0)).det ≠ 0)

include P J2 hB

theorem fq_dot (j : J) (z : EV 5) : l j ⬝ᵥ z = aq l g j * (sgm l ⬝ᵥ z - fq l g a b c d j0 j ⬝ᵥ tl (pM l g) (mM l g a b c d j0) z) := by
  rw [co_dot hB (l j) z, co_0 hB (sg_pM P J2) (sg_mM P J2 j0)]
  have := (a_pos P J2 j).ne'
  unfold fq; rw [smul_dotProduct, smul_eq_mul]; unfold aq; field_simp; ring

theorem fq_g (j : J) (v : V j) : co (pM l g) (mM l g a b c d j0) (g j v) 0 = fq l g a b c d j0 j ⬝ᵥ Fin.tail (co (pM l g) (mM l g a b c d j0) (g j v)) := by
  have := fq_dot P J2 hB j (g j v)
  rw [P.z] at this
  rw [co_0 hB (sg_pM P J2) (sg_mM P J2 j0)]
  rcases mul_eq_zero.1 this.symm with h | h
  · exact absurd h (a_pos P J2 j).ne'
  · exact sub_eq_zero.1 h

theorem q_one (j : J) (v : V j) : fq l g a b c d j0 j ⬝ᵥ Dq l g a b c d j0 j v = 1 := by
  have := fq_dot P J2 hB j (nr (sgm l) (g j) v)
  rw [lz_nr P, sg_nr P J2] at this
  rcases mul_eq_zero.1 this.symm with h | h
  · exact absurd h (a_pos P J2 j).ne'
  · exact (sub_eq_zero.1 h).symm

theorem q_lt (i j : J) (ij : i ≠ j) (v : V j) : fq l g a b c d j0 i ⬝ᵥ Dq l g a b c d j0 j v < 1 := by
  have := fq_dot P J2 hB i (nr (sgm l) (g j) v)
  have h := ln_nr P J2 i j ij v
  rw [this, sg_nr P J2] at h
  exact sub_pos.1 (pos_of_mul_pos_right h (a_pos P J2 i).le)

omit hB in
theorem q_a1 : ∑ j, aq l g j = 1 := by
  have := sg_pM P J2; rw [← this]; unfold aq; conv_rhs => rw [sgm]
  rw [sum_dotProduct]

omit hB in
theorem q_az : ∑ j, aq l g j • fq l g a b c d j0 j = 0 := by
  have e : ∀ j, aq l g j • fq l g a b c d j0 j = -fun i => l j ⬝ᵥ mM l g a b c d j0 i := fun j => by
    unfold fq; rw [smul_smul, mul_neg, mul_inv_cancel₀ (show aq l g j ≠ 0 from (a_pos P J2 j).ne'), neg_one_smul]
  simp only [e]; funext i
  have := sg_mM P J2 j0 i (a := a) (b := b) (c := c) (d := d)
  conv_lhs at this => rw [sgm, sum_dotProduct]
  simp [Finset.sum_apply, this]

omit P J2 hB in
theorem cq_mean (j : J) : cq l g a b c d j0 j = (Fintype.card (V j) : ℝ)⁻¹ • ∑ v, Dq l g a b c d j0 j v := by
  unfold cq ctr Dq; rw [map_smul, map_sum]

theorem q_oc (j : J) : fq l g a b c d j0 j ⬝ᵥ cq l g a b c d j0 j = 1 := by
  rw [cq_mean, dotProduct_smul, dotProduct_sum]; simp only [q_one P J2 hB]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]; exact inv_mul_cancel₀ (by have := Fintype.card_pos (α := V j); positivity)

omit P in
theorem q_bal : ∑ j, cq l g a b c d j0 j = 0 := by
  have := congrArg (tl (pM l g) (mM l g a b c d j0)) (bal_ctr (l := l) (g := g) J2)
  rw [map_sum, map_zero] at this
  simp only [map_sub, tl_p hB, sub_zero] at this; exact this

omit P J2 in
/-- the columns of A_j -/
theorem col {A : M4} {j : J} (h : ∀ n, mM l g a b c d j n = ∑ i, A i n • mM l g a b c d j0 i) :
    (cq l g a b c d j0 j = fun i => A i 0) ∧ Dq l g a b c d j0 j (b j) - Dq l g a b c d j0 j (a j) = (fun i => A i 1) ∧ Dq l g a b c d j0 j (c j) - Dq l g a b c d j0 j (a j) = (fun i => A i 2) ∧ Dq l g a b c d j0 j (d j) - Dq l g a b c d j0 j (a j) = fun i => A i 3 := by
  have k : ∀ n, tl (pM l g) (mM l g a b c d j0) (mM l g a b c d j n) = fun i => A i n := fun n => by
    rw [h, map_sum]; funext i
    simp [tl_U hB, Finset.sum_apply, Pi.single_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← k 0]; show _ = tl _ _ (ctr l g j - pM l g); rw [map_sub, tl_p hB, sub_zero]; rfl
  · rw [← k 1]; exact (map_sub _ _ _).symm
  · rw [← k 2]; exact (map_sub _ _ _).symm
  · rw [← k 3]; exact (map_sub _ _ _).symm

/-- the vertices in the coordinates -/
theorem co_nr (j : J) (v : V j) : up 1 (Dq l g a b c d j0 j v) ᵥ* Bm (pM l g) (mM l g a b c d j0) = nr (sgm l) (g j) v := by
  have := co_0 hB (sg_pM P J2) (sg_mM P J2 j0) (nr (sgm l) (g j) v)
  rw [sg_nr P J2] at this
  have e : up 1 (Dq l g a b c d j0 j v) = co (pM l g) (mM l g a b c d j0) (nr (sgm l) (g j) v) := by rw [← this]; exact up_eta _
  rw [e]; exact (coE hB).left_inv _

/-- the forms in the coordinates -/
theorem co_lf (j : J) : (Bm (pM l g) (mM l g a b c d j0))⁻¹ *ᵥ (aq l g j • up 1 (-fq l g a b c d j0 j)) = l j := by
  have e : aq l g j • up 1 (-fq l g a b c d j0 j) = Bm (pM l g) (mM l g a b c d j0) *ᵥ l j := by
    rw [up_smul]; funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · show aq l g j * 1 = pM l g ⬝ᵥ l j; rw [mul_one, dotProduct_comm]; rfl
    · show (aq l g j • -fq l g a b c d j0 j) k = mM l g a b c d j0 k ⬝ᵥ l j
      have := (a_pos P J2 (g := g) j).ne'
      simp only [fq, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; rw [dotProduct_comm (mM l g a b c d j0 k)]; unfold aq; field_simp
  rw [e, mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hB), one_mulVec]

end pt

section S

variable {S : Type} [TopologicalSpace S]

theorem Fam.scale {F : Set (S → ℝ)} (hF : FunCls F) {m : ℕ} {W Φ : Type} [Fintype W] [Fintype Φ] {x : S → W → EV m} {l : S → Φ → EV m} {Z : Φ → W → Prop} (P : Fam F x l Z) {k : S → W → ℝ} (kr : ∀ w, (fun y => k y w) ∈ F) (k0 : ∀ y w, 0 < k y w) :
    Fam F (fun y w => k y w • x y w) l Z where
  pol y := by simpa using pol_scale (P.pol y) (k0 y) (a := fun _ => 1) fun _ => one_pos
  tab y f w := by rw [dotProduct_smul, smul_eq_mul, mul_eq_zero, or_iff_right (k0 y w).ne']; exact P.tab y f w
  xr w := CV.smul hF (kr w) (P.xr w)
  lr := P.lr

/-- a linear change of the space and factors at the vertices -/
theorem Fam.lin {F : Set (S → ℝ)} (hF : FunCls F) {W Φ : Type} [Fintype W] [Fintype Φ] {x : S → W → EV 5} {l : S → Φ → EV 5} {Z : Φ → W → Prop} (P : Fam F x l Z) {B : S → Matrix (Fin 5) (Fin 5) ℝ} (Br : ∀ i j, (fun y => B y i j) ∈ F) (B0 : ∀ y, (B y).det ≠ 0) :
    Fam F (fun y w => x y w ᵥ* B y) (fun y f => (B y)⁻¹ *ᵥ l y f) Z := by
  have dt : ∀ y (p q : EV 5), ((B y)⁻¹ *ᵥ p) ⬝ᵥ (q ᵥ* B y) = p ⬝ᵥ q := fun y p q => by
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (B0 y)), one_mulVec, dotProduct_comm]
  refine ⟨fun y => ?_, fun y f w => by rw [dt]; exact P.tab y f w, fun w a => cls_dot hF (P.xr w) fun i => Br i a, fun f a => ?_⟩
  · let E : EV 5 ≃ₗ[ℝ] EV 5 :=
      { toFun := fun z => z ᵥ* B y, invFun := fun z => z ᵥ* (B y)⁻¹, map_add' := fun a b => Matrix.add_vecMul _ _ _, map_smul' := fun c a => Matrix.smul_vecMul _ _ _
        left_inv := fun z => by simp only [Matrix.vecMul_vecMul]; rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (B0 y)), Matrix.vecMul_one]
        right_inv := fun z => by simp only [Matrix.vecMul_vecMul]; rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (B0 y)), Matrix.vecMul_one] }
    exact pol_lin (P.pol y) E (fun z => (B y)⁻¹ *ᵥ z) fun p q => dt y p q
  · show (fun y => (fun i => (B y)⁻¹ a i) ⬝ᵥ l y f) ∈ F
    refine cls_dot hF (fun i => ?_) (P.lr f)
    have : (fun y => (B y)⁻¹ a i) = fun y => (B y).det⁻¹ * (B y).adjugate a i := by funext y; rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
    rw [this]; exact hF.mul _ (hF.inv _ (cls_det hF Br) B0) _ (cls_adj hF Br _ _)

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {l : J → S → EV 5} {g : S → ∀ j, V j → EV 5} (J2 : 2 ≤ Fintype.card J) [nV : ∀ j, Nonempty (V j)]
  (P : ∀ y, PosM (g y) fun j => l j y) (lc : ∀ j, CV (Cn S) (l j)) (gc : ∀ j v, CV (Cn S) fun y => g y j v) {a b c d : ∀ j, V j} {j0 : J}

include J2 P lc gc

omit gc J2 nV P in
theorem cs_sg : CV (Cn S) fun y => sgm fun j => l j y := CV.sum (PT4.Jl.cont_cls _) lc

theorem cs_nr (j : J) (v : V j) : CV (Cn S) fun y => nr (sgm fun j => l j y) (g y j) v :=
  CV.smul (PT4.Jl.cont_cls _) ((PT4.Jl.cont_cls _).inv _ (CV.dot (PT4.Jl.cont_cls _) (cs_sg lc) (gc j v)) fun y => (sg0 (P y) J2 j v).ne') (gc j v)

theorem cs_ctr (j : J) : CV (Cn S) fun y => ctr (fun j => l j y) (g y) j :=
  CV.smul (F := Cn S) (PT4.Jl.cont_cls _) (r := fun _ => (Fintype.card (V j) : ℝ)⁻¹) continuous_const (CV.sum (PT4.Jl.cont_cls _) fun v => cs_nr J2 P lc gc j v)

theorem cs_pM : CV (Cn S) fun y => pM (fun j => l j y) (g y) :=
  CV.smul (F := Cn S) (PT4.Jl.cont_cls _) (r := fun _ => (Fintype.card J : ℝ)⁻¹) continuous_const (CV.sum (PT4.Jl.cont_cls _) fun j => cs_ctr J2 P lc gc j)

theorem cs_mM (j : J) (n : Fin 4) : CV (Cn S) fun y => mM (fun j => l j y) (g y) a b c d j n := by
  refine Fin.cases ?_ (fun k => ?_) n
  · exact CV.sub (PT4.Jl.cont_cls _) (cs_ctr J2 P lc gc j) (cs_pM J2 P lc gc)
  · fin_cases k <;> exact CV.sub (PT4.Jl.cont_cls _) (cs_nr J2 P lc gc j _) (cs_nr J2 P lc gc j _)

theorem cs_Bm (i k : Fin 5) : (fun y => Bm (pM (fun j => l j y) (g y)) (mM (fun j => l j y) (g y) a b c d j0) i k) ∈ Cn S := by
  refine Fin.cases ?_ (fun n => ?_) i
  · exact cs_pM J2 P lc gc k
  · exact cs_mM J2 P lc gc j0 n k

variable (hB : ∀ y, (Bm (pM (fun j => l j y) (g y)) (mM (fun j => l j y) (g y) a b c d j0)).det ≠ 0)

include hB

theorem cs_tl {z : S → EV 5} (hz : CV (Cn S) z) : CV (Cn S) fun y => tl (pM (fun j => l j y) (g y)) (mM (fun j => l j y) (g y) a b c d j0) (z y) := fun k => by
  show (fun y => (z y) ⬝ᵥ fun i => (Bm (pM (fun j => l j y) (g y)) (mM (fun j => l j y) (g y) a b c d j0))⁻¹ i k.succ) ∈ Cn S
  refine cls_dot (PT4.Jl.cont_cls _) hz fun i => ?_
  have : (fun y => (Bm (pM (fun j => l j y) (g y)) (mM (fun j => l j y) (g y) a b c d j0))⁻¹ i k.succ) = fun y => (Bm (pM (fun j => l j y) (g y)) (mM (fun j => l j y) (g y) a b c d j0)).det⁻¹ * (Bm (pM (fun j => l j y) (g y)) (mM (fun j => l j y) (g y) a b c d j0)).adjugate i k.succ := by
    funext y; rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
  rw [this]
  exact (PT4.Jl.cont_cls _).mul _ ((PT4.Jl.cont_cls _).inv _ (cls_det (PT4.Jl.cont_cls _) (cs_Bm J2 P lc gc)) hB) _ (cls_adj (PT4.Jl.cont_cls _) (cs_Bm J2 P lc gc) _ _)

theorem cs_D (j : J) (v : V j) : CV (Cn S) fun y => Dq (fun j => l j y) (g y) a b c d j0 j v := cs_tl J2 P lc gc hB (cs_nr J2 P lc gc j v)

theorem cs_c (j : J) : CV (Cn S) fun y => cq (fun j => l j y) (g y) a b c d j0 j := cs_tl J2 P lc gc hB (cs_ctr J2 P lc gc j)

omit hB in
theorem cs_a (j : J) : Continuous fun y => aq (fun j => l j y) (g y) j := CV.dot (PT4.Jl.cont_cls _) (lc j) (cs_pM J2 P lc gc)

omit hB in
theorem cs_f (j : J) : CV (Cn S) fun y => fq (fun j => l j y) (g y) a b c d j0 j :=
  CV.smul (PT4.Jl.cont_cls _) (Continuous.neg (Continuous.inv₀ (cs_a J2 P lc gc j) fun y => (a_pos (P y) J2 j).ne')) fun i => CV.dot (PT4.Jl.cont_cls _) (lc j) (cs_mM J2 P lc gc j0 i)

/-- each list is a family of 3-polytopes -/
theorem chart_fam (fac : ∀ y j, Fac3 (L j) (g y j)) (j : J) [Fintype (Ft (L j))] : ∃ m : S → Ft (L j) → EV 4, Fam (Cn S) (fun y v => Dq (fun j => l j y) (g y) a b c d j0 j v) m fun f v => v ∈ f.1 := by
  obtain ⟨m, Q⟩ := co_fam (F := Cn S) (PT4.Jl.cont_cls _) (cs_pM J2 P lc gc) (cs_mM (a := a) (b := b) (c := c) (d := d) J2 P lc gc j0) hB (gc j) (fun y v => fq_g (P y) J2 (hB y) j v) fun y => fac y j
  refine ⟨m, ?_⟩
  have := Fam.scale (PT4.Jl.cont_cls _) Q (k := fun y v => ((sgm fun j => l j y) ⬝ᵥ g y j v)⁻¹) (fun v => (PT4.Jl.cont_cls _).inv _ (CV.dot (PT4.Jl.cont_cls _) (cs_sg lc) (gc j v)) fun y => (sg0 (P y) J2 j v).ne') fun y v => inv_pos.2 (sg0 (P y) J2 j v)
  convert this using 3
  unfold Dq nr; rw [map_smul]; rfl

/-- the way back to R^5 -/
theorem chart_back (X : ExtM (Cn S) (lf (fun j y => fq (fun j => l j y) (g y) a b c d j0 j) fun j y => aq (fun j => l j y) (g y) j) fun y j v => up 1 (Dq (fun j => l j y) (g y) a b c d j0 j v)) : ExtM (Cn S) l g := by
  classical
  obtain ⟨W, Φ, _, _, x, m, Z, e, f, Q, q1, q2, q3, q4, q5⟩ := X
  let E : (Σ j, V j) → W := fun u => e u.1 u.2
  have Ei : Function.Injective E := fun ⟨i, v⟩ ⟨j, w⟩ h => by
    by_cases ij : i = j
    · subst ij; exact congrArg _ (q4 i h)
    · exact absurd ((q3 j _).2 ⟨w, h⟩) (q5 i j ij _ ((q3 i _).2 ⟨v, rfl⟩))
  let k : S → W → ℝ := fun y w => if h : ∃ u, w = E u then (sgm fun j => l j y) ⬝ᵥ g y h.choose.1 h.choose.2 else 1
  have ke : ∀ y j v, k y (e j v) = (sgm fun j => l j y) ⬝ᵥ g y j v := fun y j v => by
    have h : ∃ u, e j v = E u := ⟨⟨j, v⟩, rfl⟩
    have : h.choose = ⟨j, v⟩ := (Ei h.choose_spec).symm
    simp only [k, dif_pos h]; rw [this]
  have kc : ∀ w, (fun y => k y w) ∈ Cn S := fun w => by
    by_cases h : ∃ u, w = E u
    · simp only [k, dif_pos h]; exact CV.dot (PT4.Jl.cont_cls _) (cs_sg lc) (gc _ _)
    · simp only [k, dif_neg h]; exact continuous_const
  have k0 : ∀ y w, 0 < k y w := fun y w => by
    simp only [k]; split_ifs
    · exact sg0 (P y) J2 _ _
    · exact one_pos
  refine ⟨W, Φ, _, _, _, _, Z, e, f, Fam.scale (PT4.Jl.cont_cls _) (Fam.lin (PT4.Jl.cont_cls _) Q (cs_Bm (a := a) (b := b) (c := c) (d := d) (j0 := j0) J2 P lc gc) hB) kc k0, fun y j v => ?_, fun y j => ?_, q3, q4, q5⟩
  · show k y (e j v) • (x y (e j v) ᵥ* _) = _
    rw [ke, q1, co_nr (P y) J2 (hB y)]; unfold nr
    rw [smul_smul, mul_inv_cancel₀ (sg0 (P y) J2 j v).ne', one_smul]
  · show _ *ᵥ m y (f j) = _
    rw [q2]; exact co_lf (P y) J2 (hB y) j

end S

end PT4.Jq
