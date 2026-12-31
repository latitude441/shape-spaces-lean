/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.FrameMapDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
F: functions on S, G: functions on [0,1] x S, closed under the operations (`HC`;

Frames up to a null-homotopic factor.
Products and inverses of homotopies are homotopies. `sim_col`: the coefficients c_i are in F, because they solve a linear system with the Gram matrix of the frame; P is 1 with the column j replaced by c; the column t c + (1-t) e e_j has the j-th entry t c_j + (1-t) e, which is not 0; so P is joined to the reflection diag(.., e at j, ..). For e = -1 the path (2t-1, t(1-t); t(1-t), 1-2t) joins the reflections of two coordinates; its determinant is -((1-2t)^2 + t^2 (1-t)^2).

Notes on the statements. S is any set; no topology and no compactness is used. The homotopy has t = 0 at the constant, as in `NullG`. No cited theorem.

=== STATEMENTS
* HC, hc_cd, hc_cont, Nul, Sim, sim_col, nullG_change, hgl_change : Frames up to a null-homotopic factor. F: functions on S, G: functions on [0,1] x S, closed under the operations (`HC`;
* nul_refl : The reflection in the vector j is joined to the reflection in the vector 0
* sim_pos : a positive factor in the class
-/

/-! # Two facets joint: frame classes

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false

namespace PT4.Jl

open PT4.Dm PT4.Jc PT4.Fp PT4.Jf

/-- F: functions on S, G: functions on [0,1] x S, with the closure rules -/
structure HC {S : Type} (F : Set (S → ℝ)) (G : Set (I × S → ℝ)) : Prop where
  hF : FunCls F
  hG : FunCls G
  pull : ∀ f ∈ F, (fun x : I × S => f x.2) ∈ G
  tm : (fun x : I × S => (x.1 : ℝ)) ∈ G

theorem hc_cd {k : Type} [Finite k] (S : Set (k → ℝ)) : HC (CD S) (CDT S) where
  hF := ⟨fun a ha => ⟨continuous_const, _, PT4.Jc.DF.con ha, fun _ => rfl⟩,
    fun _ ⟨c, f, h, e⟩ _ ⟨c', f', h', e'⟩ => ⟨c.add c', _, h.add h', fun y => by simp only [e, e']⟩,
    fun _ ⟨c, f, h, e⟩ _ ⟨c', f', h', e'⟩ => ⟨c.mul c', _, h.mul h', fun y => by simp only [e, e']⟩,
    fun _ ⟨c, f, h, e⟩ n => ⟨c.inv₀ n, _, h.inv, fun y => by simp only [e]⟩,
    fun _ ⟨c, f, h, e⟩ _ => ⟨c.sqrt, _, h.sqrt, fun y => by simp only [e]⟩⟩
  hG := cdt_cls S
  pull := fun _ ⟨c, f, h, e⟩ => ⟨c.comp continuous_snd, _, h.sub' Sum.inl, fun x => e x.2⟩
  tm := ⟨continuous_subtype_val.comp continuous_fst, _, PT4.Jc.DF.crd (.inr ()), fun _ => rfl⟩

theorem hc_cont (S : Type) [TopologicalSpace S] : HC {f : S → ℝ | Continuous f} {f : I × S → ℝ | Continuous f} where
  hF := Jl.cont_cls S
  hG := Jl.cont_cls _
  pull := fun _ h => Continuous.comp h continuous_snd
  tm := continuous_subtype_val.comp continuous_fst

section

variable {S : Type} {F : Set (S → ℝ)} {G : Set (I × S → ℝ)}

theorem nullG_det {M : S → M3} (h : NullG G M) (y : S) : (M y).det ≠ 0 := by
  obtain ⟨K, H, -, h2, -, h4⟩ := h; rw [← h4]; exact h2 _

theorem nullG_mul (hG : FunCls G) {M N : S → M3} (h : NullG G M) (h' : NullG G N) : NullG G fun y => M y * N y := by
  obtain ⟨K, H, h1, h2, h3, h4⟩ := h
  obtain ⟨K', H', h1', h2', h3', h4'⟩ := h'
  refine ⟨K * K', fun x => H x * H' x, fun i j => ?_, fun x => (Matrix.det_mul _ _).trans_ne (mul_ne_zero (h2 x) (h2' x)), fun y => by simp only [h3, h3'], fun y => by simp only [h4, h4']⟩
  simp only [Matrix.mul_apply]
  exact cls_sum hG _ _ fun a _ => hG.mul _ (h1 i a) _ (h1' a j)

theorem nullG_inv (hG : FunCls G) {M : S → M3} (h : NullG G M) : NullG G fun y => (M y)⁻¹ := by
  obtain ⟨K, H, h1, h2, h3, h4⟩ := h
  refine ⟨K⁻¹, fun x => (H x)⁻¹, fun i j => ?_, fun x => ?_, fun y => by simp only [h3], fun y => by simp only [h4]⟩
  · have : (fun x => (H x)⁻¹ i j) = fun x => (H x).det⁻¹ * (H x).adjugate i j := by
      funext x; rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
    rw [this]
    exact hG.mul _ (hG.inv _ (cls_det hG h1) h2) _ (cls_adj hG h1 _ _)
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero (h2 x)

/-- the constant matrix diag(s, 1, 1) -/
def Js (s : ℝ) : M3 := diagonal ![s, 1, 1]

/-- M is joined to diag(s, 1, 1) in GL_3 by a homotopy with entries in G -/
def Nul (G : Set (I × S → ℝ)) (s : ℝ) (M : S → M3) : Prop :=
  ∃ H : I × S → M3, (∀ i j, (fun x => H x i j) ∈ G) ∧ (∀ x, (H x).det ≠ 0) ∧ (∀ y, H (0, y) = Js s) ∧ ∀ y, H (1, y) = M y

theorem Js_mul (s s' : ℝ) : Js s * Js s' = Js (s * s') := by
  unfold Js; rw [diagonal_mul_diagonal]; congr 1; funext i; fin_cases i <;> simp

theorem Js_one : Js 1 = 1 := by unfold Js; rw [← diagonal_one]; congr 1; funext i; fin_cases i <;> rfl

theorem Js_det (s : ℝ) : (Js s).det = s := by simp [Js, det_diagonal, Fin.prod_univ_three]

theorem Nul.nullG {s : ℝ} {M : S → M3} (h : Nul G s M) : NullG G M := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h; exact ⟨_, H, h1, h2, h3, h4⟩

theorem Nul.mul (hG : FunCls G) {s s' : ℝ} {M N : S → M3} (h : Nul G s M) (h' : Nul G s' N) : Nul G (s * s') fun y => M y * N y := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  obtain ⟨H', h1', h2', h3', h4'⟩ := h'
  refine ⟨fun x => H x * H' x, fun i j => ?_, fun x => (Matrix.det_mul _ _).trans_ne (mul_ne_zero (h2 x) (h2' x)), fun y => by simp only [h3, h3', Js_mul], fun y => by simp only [h4, h4']⟩
  simp only [Matrix.mul_apply]
  exact cls_sum hG _ _ fun a _ => hG.mul _ (h1 i a) _ (h1' a j)

theorem Js_inv {s : ℝ} (hs : s = 1 ∨ s = -1) : (Js s)⁻¹ = Js s :=
  Matrix.inv_eq_right_inv (by rw [Js_mul]; rcases hs with rfl | rfl <;> simp [Js_one])

theorem inv_ent (hG : FunCls G) {H : I × S → M3} (h1 : ∀ i j, (fun x => H x i j) ∈ G) (h2 : ∀ x, (H x).det ≠ 0) (i j) : (fun x => (H x)⁻¹ i j) ∈ G := by
  have : (fun x => (H x)⁻¹ i j) = fun x => (H x).det⁻¹ * (H x).adjugate i j := by
    funext x; rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
  rw [this]
  exact hG.mul _ (hG.inv _ (cls_det hG h1) h2) _ (cls_adj hG h1 _ _)

theorem inv_det {A : M3} (h : A.det ≠ 0) : (A⁻¹).det ≠ 0 := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero h

theorem Nul.inv (hG : FunCls G) {s : ℝ} (hs : s = 1 ∨ s = -1) {M : S → M3} (h : Nul G s M) : Nul G s fun y => (M y)⁻¹ := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  exact ⟨fun x => (H x)⁻¹, inv_ent hG h1 h2, fun x => inv_det (h2 x), fun y => by simp only [h3, Js_inv hs], fun y => by simp only [h4]⟩

theorem ent_diag (hG : FunCls G) {v : I × S → Fin 3 → ℝ} (h : ∀ i, (fun x => v x i) ∈ G) (i j) : (fun x => (diagonal (v x) : M3) i j) ∈ G := by
  by_cases q : i = j
  · subst q; simpa using h i
  · simpa [Matrix.diagonal_apply_ne _ q] using cls_zero hG

/-- the reflection in the vector j is joined to the reflection in the vector 0 -/
theorem nul_refl (h : HC F G) {e : ℝ} (he : e = 1 ∨ e = -1) (j : Fin 3) : Nul G e fun _ : S => diagonal fun i => if i = j then e else 1 := by
  have o := cls_one h.hG
  have z := cls_zero h.hG
  have t := h.tm
  have a := cls_sub h.hG o (h.hG.add _ t _ t)
  have a' := cls_sub h.hG (h.hG.add _ t _ t) o
  have b := h.hG.mul _ t _ (cls_sub h.hG o t)
  rcases he with rfl | rfl
  · refine ⟨fun _ => 1, fun i i' => ?_, fun _ => by simp, fun _ => Js_one.symm, fun _ => ?_⟩
    · fin_cases i <;> fin_cases i' <;> first | exact o | exact z
    · simp
  · have dt : ∀ x : ℝ, (x + x - 1) * (1 - (x + x)) - x * (1 - x) * (x * (1 - x)) ≠ 0 := fun x q => by
      have e1 : (x + x - 1) = 0 := by nlinarith [mul_self_nonneg (x + x - 1), mul_self_nonneg (x * (1 - x))]
      have e2 : x = 1 / 2 := by linarith
      rw [e2] at q; norm_num at q
    fin_cases j
    · refine ⟨fun _ => Js (-1), ent_diag h.hG (v := fun _ => ![-1, 1, 1]) fun i => ?_, fun _ => by rw [Js_det]; norm_num, fun _ => rfl, fun _ => ?_⟩
      · fin_cases i; exacts [h.hG.con _ isAlgebraic_one.neg, o, o]
      · unfold Js; congr 1; funext i; fin_cases i <;> rfl
    · refine ⟨fun x => !![x.1 + x.1 - 1, x.1 * (1 - x.1), 0; x.1 * (1 - x.1), 1 - (x.1 + x.1), 0; 0, 0, 1], fun i i' => ?_, fun x => ?_, fun _ => ?_, fun _ => ?_⟩
      · fin_cases i <;> fin_cases i'
        exacts [a', b, z, b, a, z, z, z, o]
      · have := dt x.1; simp [det_fin_three]; intro q; apply this; linarith
      · ext i i'; fin_cases i <;> fin_cases i' <;> simp [Js]
      · ext i i'; fin_cases i <;> fin_cases i' <;> simp <;> norm_num
    · refine ⟨fun x => !![x.1 + x.1 - 1, 0, x.1 * (1 - x.1); 0, 1, 0; x.1 * (1 - x.1), 0, 1 - (x.1 + x.1)], fun i i' => ?_, fun x => ?_, fun _ => ?_, fun _ => ?_⟩
      · fin_cases i <;> fin_cases i'
        exacts [a', z, b, z, o, z, b, z, a]
      · have := dt x.1; simp [det_fin_three]; intro q; apply this; linarith
      · ext i i'; fin_cases i <;> fin_cases i' <;> simp [Js]
      · ext i i'; fin_cases i <;> fin_cases i' <;> simp <;> norm_num

/-- the frames b' and b differ by a factor that is joined to diag(s, 1, 1) -/
def SimS (G : Set (I × S → ℝ)) (s : ℝ) (b b' : S → Fin 3 → EV 5) : Prop := ∃ P : S → M3, Nul G s P ∧ ∀ y j, b' y j = ∑ i, P y i j • b y i

/-- the same with one of the two signs -/
def Sim (G : Set (I × S → ℝ)) (b b' : S → Fin 3 → EV 5) : Prop := ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ SimS G s b b'

theorem comb_mul {b b' b'' : Fin 3 → EV 5} {P Q : M3} (h : ∀ j, b' j = ∑ i, P i j • b i) (h' : ∀ j, b'' j = ∑ i, Q i j • b' i) (j) : b'' j = ∑ i, (P * Q) i j • b i := by
  rw [h']; simp only [h, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]

theorem comb_one (b : Fin 3 → EV 5) (j) : ∑ i, (1 : M3) i j • b i = b j := by
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [Matrix.one_apply_ne hi, zero_smul]) (fun h => absurd (Finset.mem_univ _) h), Matrix.one_apply_eq, one_smul]

theorem comb_inv {b b' : Fin 3 → EV 5} {P : M3} (hP : P.det ≠ 0) (h : ∀ j, b' j = ∑ i, P i j • b i) (j) : b j = ∑ i, P⁻¹ i j • b' i := by
  have : (b j = ∑ i, (P * P⁻¹) i j • b i) := by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hP), comb_one]
  rw [this]
  simp only [h, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]

theorem Sim.trans (hG : FunCls G) {b b' b'' : S → Fin 3 → EV 5} (h : Sim G b b') (h' : Sim G b' b'') : Sim G b b'' := by
  obtain ⟨s, hs, P, p, e⟩ := h
  obtain ⟨s', hs', Q, q, e'⟩ := h'
  exact ⟨s * s', by rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> norm_num, _, p.mul hG q, fun y => comb_mul (e y) (e' y)⟩

theorem Sim.symm (hG : FunCls G) {b b' : S → Fin 3 → EV 5} (h : Sim G b b') : Sim G b' b := by
  obtain ⟨s, hs, P, p, e⟩ := h
  exact ⟨s, hs, _, p.inv hG hs, fun y => comb_inv (nullG_det p.nullG y) (e y)⟩

theorem Sim.refl (hG : FunCls G) (b : S → Fin 3 → EV 5) : Sim G b b := ⟨1, .inl rfl, fun _ => 1, ⟨fun _ => 1, fun i j => by
  show (fun _ => (1 : M3) i j) ∈ G
  rw [Matrix.one_apply]; split_ifs; exacts [cls_one hG, cls_zero hG], fun _ => by simp, fun _ => Js_one.symm, fun _ => rfl⟩, fun y j => (comb_one _ j).symm⟩

/-- a positive factor in the class -/
theorem sim_pos (h : HC F G) {b b' : S → Fin 3 → EV 5} {r : S → ℝ} (rF : r ∈ F) (r0 : ∀ y, 0 < r y) (e : ∀ y j, b' y j = r y • b y j) : Sim G b b' := by
  let u : I × S → ℝ := fun x => x.1 * r x.2 + (1 - x.1)
  have hu : u ∈ G := h.hG.add _ (h.hG.mul _ h.tm _ (h.pull _ rF)) _ (cls_sub h.hG (cls_one h.hG) h.tm)
  have u0 : ∀ x, 0 < u x := fun x => by
    have a := x.1.2.1; have b := x.1.2.2; have c := r0 x.2
    by_cases q : (x.1 : ℝ) = 0
    · simp only [u, q]; norm_num
    · have : 0 < (x.1 : ℝ) := lt_of_le_of_ne a (Ne.symm q)
      simp only [u]; nlinarith [mul_pos this c]
  refine ⟨1, .inl rfl, fun y => diagonal fun _ => r y, ⟨fun x => diagonal fun _ => u x, fun i j => ?_, fun x => ?_, fun y => ?_, fun y => ?_⟩, fun y j => ?_⟩
  · by_cases q : i = j
    · subst q; simpa using hu
    · simpa [Matrix.diagonal_apply_ne _ q] using cls_zero h.hG
  · rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun _ _ => (u0 x).ne'
  · simp [u, Js_one]
  · simp [u]
  · rw [e]; simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- ONE VECTOR CHANGES, and its coefficient at the old vector has one sign e = 1 or -1 -/
theorem sim_col (h : HC F G) {b b' : S → Fin 3 → EV 5} (br : ∀ i, CV F fun y => b y i) (br' : ∀ i, CV F fun y => b' y i) (li : ∀ y, LinearIndependent ℝ (b y)) (j : Fin 3) (ij : ∀ y i, i ≠ j → b' y i = b y i) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hc : ∀ y, ∃ c : Fin 3 → ℝ, b' y j = ∑ i, c i • b y i ∧ 0 < e * c j) : Sim G b b' := by
  choose c c1 c2 using hc
  -- the coefficients are in the class: the Gram matrix
  let R : S → M3 := fun y a i => b y a ⬝ᵥ b y i
  have Rr : ∀ a i, (fun y => R y a i) ∈ F := fun a i => CV.dot h.hF (br a) (br i)
  have Rv : ∀ y (v : Fin 3 → ℝ) a, (R y *ᵥ v) a = b y a ⬝ᵥ ∑ i, v i • b y i := fun y v a => by
    simp only [R, Matrix.mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    rw [dotProduct]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have Rd : ∀ y, (R y).det ≠ 0 := fun y q => by
    obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 q
    have z : (∑ i, v i • b y i) ⬝ᵥ (∑ i, v i • b y i) = 0 := by
      conv_lhs => rw [sum_dotProduct]
      exact Finset.sum_eq_zero fun a _ => by rw [smul_dotProduct, ← Rv, hv]; simp
    exact v0 (funext (Fintype.linearIndependent_iff.1 (li y) v (dotProduct_self_eq_zero.1 z)))
  have cr : ∀ i, (fun y => c y i) ∈ F := fun i => by
    have : (fun y => c y i) = fun y => ∑ a, ((R y).det⁻¹ * (R y).adjugate i a) * (b y a ⬝ᵥ b' y j) := by
      funext y
      have e1 : R y *ᵥ c y = fun a => b y a ⬝ᵥ b' y j := funext fun a => by rw [Rv, ← c1]
      have e2 : c y = (R y)⁻¹ *ᵥ fun a => b y a ⬝ᵥ b' y j := by
        rw [← e1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (Rd y)), Matrix.one_mulVec]
      rw [congrFun e2 i, Matrix.inv_def, Ring.inverse_eq_inv']; rfl
    rw [this]
    exact cls_sum h.hF _ _ fun a _ => h.hF.mul _ (h.hF.mul _ (h.hF.inv _ (cls_det h.hF Rr) Rd) _ (cls_adj h.hF Rr _ _)) _ (CV.dot h.hF (br a) (br' j))
  have ea : IsAlgebraic ℚ e := by rcases he with rfl | rfl; exacts [isAlgebraic_one, isAlgebraic_one.neg]
  let u : Fin 3 → I × S → ℝ := fun i x => x.1 * c x.2 i + (1 - x.1) * (if i = j then e else 0)
  have hu : ∀ i, u i ∈ G := fun i => h.hG.add _ (h.hG.mul _ h.tm _ (h.pull _ (cr i))) _ (h.hG.mul _ (cls_sub h.hG (cls_one h.hG) h.tm) _ (h.hG.con _ (by split_ifs; exacts [ea, isAlgebraic_zero])))
  have uj : ∀ x, u j x ≠ 0 := fun x => by
    have a := x.1.2.1; have b := x.1.2.2; have c0 := c2 x.2
    have ee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
    have eq : e * u j x = x.1 * (e * c x.2 j) + (1 - x.1) := by
      simp only [u, ite_true]; linear_combination (1 - (x.1 : ℝ)) * ee
    have : 0 < e * u j x := by
      rw [eq]
      by_cases q : (x.1 : ℝ) = 0
      · rw [q]; norm_num
      · have : 0 < (x.1 : ℝ) := lt_of_le_of_ne a (Ne.symm q)
        nlinarith [mul_pos this c0]
    exact right_ne_zero_of_mul this.ne'
  let H : I × S → M3 := fun x => Matrix.of fun i i' => if i' = j then u i x else if i = i' then 1 else 0
  have hd : ∀ x, (H x).det = u j x := fun x => by
    rw [det_fin_three]; fin_cases j <;> simp [H]
  let D : M3 := diagonal fun i => if i = j then e else 1
  have DD : D * D = 1 := by
    simp only [D]; rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
    split_ifs; exacts [by rcases he with rfl | rfl <;> norm_num, one_mul _]
  have Dd : D.det ≠ 0 := fun q => by have := congrArg Matrix.det DD; rw [Matrix.det_mul, q, zero_mul, det_one] at this; exact zero_ne_one this
  have He : ∀ i i', (fun x => H x i i') ∈ G := fun i i' => by
    by_cases q : i' = j
    · simpa [H, q] using hu i
    · by_cases q' : i = i'
      · simpa [H, q, q'] using cls_one h.hG
      · simpa [H, q, q'] using cls_zero h.hG
  have H0 : ∀ y, H (0, y) = D := fun y => by
    ext i i'
    by_cases q : i' = j
    · subst q
      by_cases q' : i = i'
      · subst q'; simp [H, u, D]
      · simp [H, u, D, q']
    · by_cases q' : i = i'
      · subst q'; simp [H, D, q]
      · simp [H, D, q, q']
  obtain ⟨W, w1, w2, w3, w4⟩ := nul_refl (S := S) h he j
  have De : ∀ i i', (fun _ : I × S => D i i') ∈ G := ent_diag h.hG (v := fun _ i => if i = j then e else 1) fun i => h.hG.con _ (by split_ifs; exacts [ea, isAlgebraic_one])
  have m2 : ∀ {A B : I × S → M3}, (∀ i i', (fun x => A x i i') ∈ G) → (∀ i i', (fun x => B x i i') ∈ G) → ∀ i i', (fun x => (A x * B x) i i') ∈ G := fun a b i i' => by
    simp only [Matrix.mul_apply]; exact cls_sum h.hG _ _ fun k _ => h.hG.mul _ (a i k) _ (b k i')
  refine ⟨e, he, fun y => H (1, y), ⟨fun x => H x * (D * W x), m2 He (m2 De w1), fun x => ?_, fun y => ?_, fun y => ?_⟩, fun y i' => ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul, hd]; exact mul_ne_zero (uj x) (mul_ne_zero Dd (w2 x))
  · show H (0, y) * (D * W (0, y)) = _
    rw [H0, w3, ← Matrix.mul_assoc, DD, Matrix.one_mul]
  · show H (1, y) * (D * W (1, y)) = _
    rw [w4]; show H (1, y) * (D * D) = _; rw [DD, Matrix.mul_one]
  · by_cases q : i' = j
    · subst q; rw [c1]; exact Finset.sum_congr rfl fun i _ => by simp [H, u]
    · rw [ij y i' q, ← comb_one (b y) i']; exact Finset.sum_congr rfl fun i _ => by simp [H, q, Matrix.one_apply]

/-- M and N are joined in GL_3 by a homotopy with entries in G -/
def Hgl (G : Set (I × S → ℝ)) (M N : S → M3) : Prop :=
  ∃ H : I × S → M3, (∀ i j, (fun x => H x i j) ∈ G) ∧ (∀ x, (H x).det ≠ 0) ∧ (∀ y, H (0, y) = M y) ∧ ∀ y, H (1, y) = N y

/-- two frame maps for two choices of the frames -/
theorem nullG_change {b b' d d' : S → Fin 3 → EV 5} (li : ∀ y, LinearIndependent ℝ (b y)) (h : Sim G b b') (h' : Sim G d d') {M M0 : S → M3} (e : ∀ y j, d y j = ∑ i, M y i j • b y i) (e0 : ∀ y j, d' y j = ∑ i, M0 y i j • b' y i) :
    ∃ (s s' : ℝ) (P Q : S → M3), (s = 1 ∨ s = -1) ∧ (s' = 1 ∨ s' = -1) ∧ Nul G s P ∧ Nul G s' Q ∧ (∀ y j, b' y j = ∑ i, P y i j • b y i) ∧ (∀ y j, d' y j = ∑ i, Q y i j • d y i) ∧ (∀ y, M0 y = (P y)⁻¹ * M y * Q y) := by
  obtain ⟨s, hs, P, p, r⟩ := h
  obtain ⟨s', hs', Q, q, r'⟩ := h'
  have key : ∀ y, M0 y = (P y)⁻¹ * M y * Q y := fun y => by
    have a := comb_mul (e y) (r' y)
    have b1 := comb_mul (r y) (e0 y)
    have : M y * Q y = P y * M0 y := by
      ext i j
      have z : ∑ i, ((M y * Q y) i j - (P y * M0 y) i j) • b y i = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]; rw [← a, ← b1, sub_self]
      exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (li y) _ z i)
    rw [Matrix.mul_assoc, this, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (nullG_det p.nullG y)), Matrix.one_mul]
  exact ⟨s, s', P, Q, hs, hs', p, q, r, r', key⟩

/-- the homotopy form: M0 is joined to diag(s,1,1) M diag(s',1,1) -/
theorem hgl_change (h : HC F G) {M M0 : S → M3} (m : ∀ i j, (fun y => M y i j) ∈ F) (md : ∀ y, (M y).det ≠ 0) {s s' : ℝ} (hs : s = 1 ∨ s = -1) {P Q : S → M3} (p : Nul G s P) (q : Nul G s' Q) (e : ∀ y, M0 y = (P y)⁻¹ * M y * Q y) :
    Hgl G (fun y => Js s * M y * Js s') M0 := by
  obtain ⟨A, a1, a2, a3, a4⟩ := p.inv h.hG hs
  obtain ⟨B, b1, b2, b3, b4⟩ := q
  have m2 : ∀ {A B : I × S → M3}, (∀ i i', (fun x => A x i i') ∈ G) → (∀ i i', (fun x => B x i i') ∈ G) → ∀ i i', (fun x => (A x * B x) i i') ∈ G := fun a b i i' => by
    simp only [Matrix.mul_apply]; exact cls_sum h.hG _ _ fun k _ => h.hG.mul _ (a i k) _ (b k i')
  exact ⟨fun x => A x * M x.2 * B x, m2 (m2 a1 fun i j => h.pull _ (m i j)) b1, fun x => by rw [Matrix.det_mul, Matrix.det_mul]; exact mul_ne_zero (mul_ne_zero (a2 x) (md x.2)) (b2 x), fun y => by simp only [a3, b3], fun y => by simp only [a4, b4, e]⟩

theorem nullG_change' (hG : FunCls G) {s s' : ℝ} {P Q M M0 : S → M3} (p : Nul G s P) (q : Nul G s' Q) (e : ∀ y, M0 y = (P y)⁻¹ * M y * Q y) (m : NullG G M) : NullG G M0 := by
  rw [funext e]; exact nullG_mul hG (nullG_mul hG (nullG_inv hG p.nullG) m) q.nullG

end

end PT4.Jl
