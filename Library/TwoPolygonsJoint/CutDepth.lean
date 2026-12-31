/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.GlueNames
public import Library.FacetFamilyDim.Depth

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

The depths of the cuts as regular functions, without a marked facet.
Each condition on e(y) or c(y) is one of finitely many inequalities e(y) < g_i(y), where g_i > 0 is regular over Q in y (the coordinates of the forms in the frame of a corner are regular, by the rule of Cramer). `fam_low` gives one regular function below finitely many positive regular ones: (1 + sum 1/g_i)^-1. So the lemma on small functions of the text (R7) is not used here.

Notes on the statements. S is any basic set, not compact and not closed. No cited theorem.

=== STATEMENTS
* depth_c : The depths of the cuts as regular functions, without a marked facet.
* depth_e : a regular e : S -> (0, 1] with `SmJ` for each y.
* bddE : The coordinates in the frame of depth e <= 1 have the same bound
-/

/-! # Two polygons joint: cut depth

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Jc

export PT4.Pa (iv)

end PT4.Jc

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jc

open PT4.Dm PT4.Fp

open PT4.Pa (iv iv_mul mul_iv)

open PT4.Fa (qr fam_low Reg.one Reg.zero Reg.dot Reg.inv Reg.iv)

section one

variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {J : G → Type} [∀ v, Fintype (J v)] {C : CombJ D G N L B J}

variable {H : N → EV (D + 2)} {s : EV (D + 2)} {u : G → EV (D + 2)} {f : B → EV (D + 2)}

/-- the coordinates at a corner -/
noncomputable def Md (C : CombJ D G N L B J) (H : N → EV (D + 2)) (s : EV (D + 2)) (v : G) (e : ℝ) : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ :=
  fun i => Fin.lastCases (motive := fun _ => EV (D + 2)) s (fun m : Fin (D + 1) => e⁻¹ • H (C.Hv v m)) i

theorem Md_c (v : G) (e : ℝ) (y : EV (D + 2)) (m : Fin (D + 1)) : (Md C H s v e *ᵥ y) m.castSucc = e⁻¹ * (H (C.Hv v m) ⬝ᵥ y) := by
  show Md C H s v e m.castSucc ⬝ᵥ y = _
  unfold Md; rw [Fin.lastCases_castSucc, smul_dotProduct, smul_eq_mul]

theorem Md_4 (v : G) (e : ℝ) (y : EV (D + 2)) : (Md C H s v e *ᵥ y) (Fin.last (D + 1)) = s ⬝ᵥ y := by
  show Md C H s v e (Fin.last (D + 1)) ⬝ᵥ y = _
  unfold Md; rw [Fin.lastCases_last]

theorem RlzJ.Md_det (R : RlzJ C H s u f) (v : G) {e : ℝ} (e0 : e ≠ 0) : (Md C H s v e).det ≠ 0 := by
  intro h
  obtain ⟨y, y0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  obtain ⟨c, rfl⟩ := R.uk v y fun m => by
    have := congrFun hy m.castSucc
    rw [Md_c] at this
    exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero e0)
  have := congrFun hy (Fin.last (D + 1))
  rw [Md_4, dotProduct_smul, R.us, smul_eq_mul, mul_one] at this
  have c0 : c = 0 := this
  exact y0 (by rw [c0, zero_smul])

/-- the coordinates of a form at a corner -/
noncomputable def dc (C : CombJ D G N L B J) (H : N → EV (D + 2)) (s : EV (D + 2)) (v : G) (t : EV (D + 2)) : EV (D + 2) := t ᵥ* iv (Md C H s v 1)

/-- a bound for the coordinates -/
noncomputable def Kb (C : CombJ D G N L B J) (H : N → EV (D + 2)) (s : EV (D + 2)) (v : G) (t : EV (D + 2)) : ℝ := ((D : ℝ) + 5) + ∑ i, dc C H s v t i * dc C H s v t i

theorem Kb_ge (v : G) (t : EV (D + 2)) : 5 ≤ Kb C H s v t := by
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (dc C H s v t i)
  have d0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  unfold Kb; linarith

theorem dc_dot (R : RlzJ C H s u f) (v : G) (t y : EV (D + 2)) : t ⬝ᵥ y = dc C H s v t (Fin.last (D + 1)) * (s ⬝ᵥ y) + ∑ m : Fin (D + 1), dc C H s v t m.castSucc * (H (C.Hv v m) ⬝ᵥ y) := by
  have d := R.Md_det v one_ne_zero
  have h1 : dc C H s v t ⬝ᵥ (Md C H s v 1 *ᵥ y) = t ⬝ᵥ y := by
    unfold dc; rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, iv_mul d, Matrix.one_mulVec]
  rw [← h1]
  have e1 : dc C H s v t ⬝ᵥ (Md C H s v 1 *ᵥ y) = ∑ m : Fin (D + 1), dc C H s v t m.castSucc * (Md C H s v 1 *ᵥ y) m.castSucc + dc C H s v t (Fin.last (D + 1)) * (Md C H s v 1 *ᵥ y) (Fin.last (D + 1)) := Fin.sum_univ_castSucc _
  rw [e1, Md_4, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun m _ => by rw [Md_c, inv_one, one_mul]

theorem dc_4 (R : RlzJ C H s u f) (v : G) (t : EV (D + 2)) : dc C H s v t (Fin.last (D + 1)) = t ⬝ᵥ u v := by
  rw [dc_dot R v t (u v), R.us, mul_one, Finset.sum_eq_zero fun m _ => by rw [(R.un _ _).2.2 ⟨m, rfl⟩, mul_zero], add_zero]

theorem dc_sum (v : G) (t : EV (D + 2)) : |dc C H s v t (Fin.last (D + 1))| + ∑ m : Fin (D + 1), |dc C H s v t m.castSucc| < Kb C H s v t := by
  have a : ∀ x : ℝ, |x| ≤ 1 / 2 + x * x := fun x => by rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [sq_nonneg (x - 1/2), sq_nonneg (x + 1/2)]
  unfold Kb
  have e1 : ∑ i, dc C H s v t i * dc C H s v t i = ∑ m : Fin (D + 1), dc C H s v t m.castSucc * dc C H s v t m.castSucc + dc C H s v t (Fin.last (D + 1)) * dc C H s v t (Fin.last (D + 1)) := Fin.sum_univ_castSucc _
  rw [e1]
  have h1 : ∑ m : Fin (D + 1), |dc C H s v t m.castSucc| ≤ ∑ m : Fin (D + 1), (1 / 2 + dc C H s v t m.castSucc * dc C H s v t m.castSucc) := Finset.sum_le_sum fun m _ => a _
  rw [Finset.sum_add_distrib] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h2 := a (dc C H s v t (Fin.last (D + 1)))
  have d0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  push_cast at h1; linarith

/-- the coordinates in the frame of depth e <= 1 have the same bound -/
theorem bddE (R : RlzJ C H s u f) (v : G) (t : EV (D + 2)) {e : ℝ} (e0 : 0 < e) (e1 : e ≤ 1) (i : Fin (D + 2)) : |(t ᵥ* iv (Md C H s v e)) i| < Kb C H s v t := by
  have dt := R.Md_det v e0.ne'
  have ds := dc_sum (C := C) (H := H) (s := s) v t
  have key : ∀ z : EV (D + 2), (t ᵥ* iv (Md C H s v e)) ⬝ᵥ z = dc C H s v t (Fin.last (D + 1)) * z (Fin.last (D + 1)) + ∑ m : Fin (D + 1), dc C H s v t m.castSucc * (e * z m.castSucc) := fun z => by
    have hz : Md C H s v e *ᵥ (iv (Md C H s v e) *ᵥ z) = z := by rw [Matrix.mulVec_mulVec, mul_iv dt, Matrix.one_mulVec]
    rw [← Matrix.dotProduct_mulVec, dc_dot R v t]
    have a4 := Md_4 (C := C) (H := H) (s := s) v e (iv (Md C H s v e) *ᵥ z)
    have ac := Md_c (C := C) (H := H) (s := s) v e (iv (Md C H s v e) *ᵥ z)
    rw [hz] at a4 ac
    rw [← a4]; congr 1
    exact Finset.sum_congr rfl fun m _ => by rw [ac, ← mul_assoc e, mul_inv_cancel₀ e0.ne', one_mul]
  have := key (Pi.single i 1)
  rw [dotProduct_single, mul_one] at this
  rw [this]
  have S0 : 0 ≤ ∑ m : Fin (D + 1), |dc C H s v t m.castSucc| := Finset.sum_nonneg fun m _ => abs_nonneg _
  refine Fin.lastCases ?_ (fun m => ?_) i
  · have : ∀ m : Fin (D + 1), (Pi.single (Fin.last (D + 1)) 1 : EV (D + 2)) m.castSucc = 0 := fun m => Pi.single_eq_of_ne (Fin.castSucc_lt_last m).ne 1
    simp only [this, mul_zero, Finset.sum_const_zero, add_zero]
    rw [show (Pi.single (Fin.last (D + 1)) 1 : EV (D + 2)) (Fin.last (D + 1)) = 1 from Pi.single_eq_same _ _, mul_one]; linarith
  · have k4 : (Pi.single m.castSucc 1 : EV (D + 2)) (Fin.last (D + 1)) = 0 := Pi.single_eq_of_ne (Fin.castSucc_lt_last m).ne' 1
    have km : ∀ m' : Fin (D + 1), (Pi.single m.castSucc 1 : EV (D + 2)) m'.castSucc = if m' = m then 1 else 0 := fun m' => by rw [Pi.single_apply]; simp
    simp only [k4, km, mul_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [abs_mul, abs_of_pos e0]
    have b1 := Finset.single_le_sum (f := fun m : Fin (D + 1) => |dc C H s v t m.castSucc|) (fun m _ => abs_nonneg _) (Finset.mem_univ m)
    have b2 := mul_le_mul_of_nonneg_left e1 (abs_nonneg (dc C H s v t m.castSucc))
    have := abs_nonneg (dc C H s v t (Fin.last (D + 1)))
    linarith

/-- (corner) -/
theorem near1E (R : RlzJ C H s u f) (v : G) (z : EV (D + 2)) {e : ℝ} (e0 : 0 < e) (he : e * (120 * Kb C H s v z) ≤ z ⬝ᵥ u v) {y : EV (D + 2)} (hy : ∀ m, 0 ≤ H (C.Hv v m) ⬝ᵥ y) (hh : capJ C H s e v ⬝ᵥ y ≤ 0) :
    60 * e * (s ⬝ᵥ y) ≤ z ⬝ᵥ y := by
  have K5 := Kb_ge (C := C) (H := H) (s := s) v z
  have ds := dc_sum (C := C) (H := H) (s := s) v z
  rw [capJ_dot] at hh
  have hs : ∀ m, H (C.Hv v m) ⬝ᵥ y ≤ 40 * e * (s ⬝ᵥ y) := fun m => by
    have a1 : H (C.Hv v m) ⬝ᵥ y ≤ ∑ m, H (C.Hv v m) ⬝ᵥ y := Finset.single_le_sum (f := fun m => H (C.Hv v m) ⬝ᵥ y) (fun m _ => hy m) (Finset.mem_univ m)
    linarith
  have s0 : 0 ≤ s ⬝ᵥ y := nonneg_of_mul_nonneg_right ((hy 0).trans (hs 0)) (by linarith)
  have b : -((∑ m : Fin (D + 1), |dc C H s v z m.castSucc|) * (40 * e * (s ⬝ᵥ y))) ≤ ∑ m : Fin (D + 1), dc C H s v z m.castSucc * (H (C.Hv v m) ⬝ᵥ y) := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    have a1 := mul_le_mul_of_nonneg_left (hs m) (abs_nonneg (dc C H s v z m.castSucc))
    have a2 := mul_le_mul_of_nonneg_right (neg_abs_le (dc C H s v z m.castSucc)) (hy m)
    linarith
  have es : 0 ≤ e * (s ⬝ᵥ y) := mul_nonneg e0.le s0
  have a1 : (∑ m : Fin (D + 1), |dc C H s v z m.castSucc|) * (40 * e * (s ⬝ᵥ y)) ≤ Kb C H s v z * (40 * e * (s ⬝ᵥ y)) :=
    mul_le_mul_of_nonneg_right (by have := abs_nonneg (dc C H s v z (Fin.last (D + 1))); linarith) (by linarith)
  have a2 := mul_le_mul_of_nonneg_right he s0
  have a3 := mul_le_mul_of_nonneg_left K5 es
  rw [dc_dot R v z y, dc_4 R]
  linarith

theorem pos_lowE (R : RlzJ C H s u f) (z : EV (D + 2)) {c : ℝ} (hu : ∀ v, c ≤ z ⬝ᵥ u v) (hf : ∀ b, c ≤ z ⬝ᵥ f b) {y : EV (D + 2)} (h3 : ∀ n, 0 ≤ H n ⬝ᵥ y) : c * (s ⬝ᵥ y) ≤ z ⬝ᵥ y := by
  obtain ⟨a, b, a0, b0, e⟩ := R.comp y h3
  rw [PT4.Dm.Rlz.val e, PT4.Dm.Rlz.val e, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun v _ => ?_) (Finset.sum_le_sum fun w _ => ?_)
  · rw [R.us, mul_one, mul_comm]; exact mul_le_mul_of_nonneg_left (hu v) (a0 v)
  · rw [R.fs, mul_one, mul_comm]; exact mul_le_mul_of_nonneg_left (hf w) (b0 w)

/-- the sum of the three forms of an edge and a form -/
def Le (C : CombJ D G N L B J) (H : N → EV (D + 2)) (l : L) (z : EV (D + 2)) : EV (D + 2) := z + ∑ i, H (C.tri l i)

theorem Le_dot (l : L) (z y : EV (D + 2)) : Le C H l z ⬝ᵥ y = z ⬝ᵥ y + ∑ i, H (C.tri l i) ⬝ᵥ y := by rw [Le, add_dotProduct, sum_dotProduct]

/-- the form n is at no end of the edge l -/
def offE (C : CombJ D G N L B J) (l : L) (n : N) : Prop := (∀ m, C.Hv (C.e0 l) m ≠ n) ∧ ∀ m, C.Hv (C.e1 l) m ≠ n

/-- `SmJ` from finitely many inequalities -/
theorem smE (R : RlzJ C H s u f) {e : ℝ} (e0 : 0 < e) (h2 : ∀ v n, (∀ m, C.Hv v m ≠ n) → e * (120 * Kb C H s v (H n)) ≤ H n ⬝ᵥ u v)
    (h3 : ∀ l b, 60 * e ≤ Le C H l 0 ⬝ᵥ f b) (h4 : ∀ l n, offE C l n → ∀ v, 60 * e ≤ Le C H l (H n) ⬝ᵥ u v) (h4' : ∀ l n, offE C l n → ∀ b, 60 * e ≤ Le C H l (H n) ⬝ᵥ f b) :
    SmJ C H s f e := by
  refine ⟨e0, fun v y y0 hy hh => ?_, fun l b => by have := h3 l b; rwa [Le_dot, zero_dotProduct, zero_add] at this, fun l y hy n a b => by rw [← Le_dot]; exact pos_lowE R _ (h4 l n ⟨a, b⟩) (h4' l n ⟨a, b⟩) hy⟩
  have hh' := hh
  rw [capJ_dot] at hh'
  have t0 : ∀ m ∈ Finset.univ, 0 ≤ H (C.Hv v m) ⬝ᵥ y := fun m _ => hy m
  have s0 : 0 < s ⬝ᵥ y := by
    have b0 := Finset.sum_nonneg t0
    have b1 : 0 ≤ s ⬝ᵥ y := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (40 * e) * (s ⬝ᵥ y)) (by linarith)
    refine lt_of_le_of_ne b1 fun q => y0 ?_
    rw [← q, mul_zero, sub_zero] at hh'
    have b2 := (Finset.sum_eq_zero_iff_of_nonneg t0).1 (le_antisymm hh' b0)
    obtain ⟨c, hc⟩ := R.uk v y fun m => b2 m (Finset.mem_univ m)
    rw [hc, dotProduct_smul, R.us, smul_eq_mul, mul_one] at q
    rw [hc, ← q, zero_smul]
  have es := mul_pos e0 s0
  have b3 : ∀ n, (∀ m, C.Hv v m ≠ n) → 50 * e * (s ⬝ᵥ y) ≤ H n ⬝ᵥ y := fun n q => by
    have := near1E R v (H n) e0 (h2 v n q) hy hh; linarith
  refine ⟨s0, fun n => ?_, b3⟩
  by_cases q : ∀ m, C.Hv v m ≠ n
  · have := b3 n q; linarith
  · push Not at q; obtain ⟨m, rfl⟩ := q; exact hy m

theorem Le_pos (R : RlzJ C H s u f) (l : L) : (∀ b, 0 < Le C H l 0 ⬝ᵥ f b) ∧ ∀ n, offE C l n → (∀ v, 0 < Le C H l (H n) ⬝ᵥ u v) ∧ ∀ b, 0 < Le C H l (H n) ⬝ᵥ f b := by
  have Lf : ∀ b, 0 < ∑ i, H (C.tri l i) ⬝ᵥ f b := fun b => by
    obtain ⟨i, hi⟩ := C.bz l b
    exact Finset.sum_pos' (fun i _ => (R.fn _ b).1) ⟨i, Finset.mem_univ i, lt_of_le_of_ne (R.fn _ b).1 fun e => hi ((R.fn _ b).2.1 e.symm)⟩
  have Lu : ∀ v, 0 ≤ ∑ i, H (C.tri l i) ⬝ᵥ u v := fun v => Finset.sum_nonneg fun i _ => (R.un _ v).1
  refine ⟨fun b => by rw [Le_dot, zero_dotProduct, zero_add]; exact Lf b, fun n q => ⟨fun v => ?_, fun b => by rw [Le_dot]; linarith [Lf b, (R.fn n b).1]⟩⟩
  rw [Le_dot]
  refine lt_of_le_of_ne (add_nonneg (R.un n v).1 (Lu v)) fun e => ?_
  obtain ⟨e1, e2⟩ := (add_eq_zero_iff_of_nonneg (R.un n v).1 (Lu v)).1 e.symm
  obtain ⟨m, hm⟩ := (R.un n v).2.1 e1
  rcases C.only l v (fun i => (R.un _ v).2.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => (R.un _ v).1).1 e2 i (Finset.mem_univ i))) with rfl | rfl
  exacts [q.1 m hm, q.2 m hm]

/-! ## The parameter of an edge -/
/-- the parameter of the edge l; a l is the place of l at its first end -/
noncomputable def thE (C : CombJ D G N L B J) (H : N → EV (D + 2)) (u : G → EV (D + 2)) (a : ∀ l, J (C.e0 l)) (l : L) : EV (D + 2) := (H (C.Hv (C.e0 l) (C.ax _ (a l))) ⬝ᵥ u (C.e1 l))⁻¹ • H (C.Hv (C.e0 l) (C.ax _ (a l)))

/-- a bound for it -/
noncomputable def thM (C : CombJ D G N L B J) (H : N → EV (D + 2)) (u : G → EV (D + 2)) (f : B → EV (D + 2)) (a : ∀ l, J (C.e0 l)) (l : L) : ℝ := 1 + ∑ v, thE C H u a l ⬝ᵥ u v + ∑ w, thE C H u a l ⬝ᵥ f w

variable {a : ∀ l, J (C.e0 l)} (ha : ∀ l, C.ed (C.e0 l) (a l) = l)

include ha

theorem th_pos (R : RlzJ C H s u f) (l : L) : 0 < H (C.Hv (C.e0 l) (C.ax _ (a l))) ⬝ᵥ u (C.e1 l) := by
  refine lt_of_le_of_ne (R.un _ _).1 fun e => C.ne l (C.inj _ _ fun m => ?_)
  rcases (C.qp (C.e0 l)).cases (a l) m with rfl | ⟨i, rfl⟩
  · exact (R.un _ _).2.1 e.symm
  · obtain ⟨a1, h1⟩ := C.at1 l
    exact ⟨C.q (C.e1 l) a1 i, by rw [C.qt, C.qt, h1, ha]⟩

theorem th_nn (R : RlzJ C H s u f) (l : L) {y : EV (D + 2)} (hy : ∀ n, 0 ≤ H n ⬝ᵥ y) : 0 ≤ thE C H u a l ⬝ᵥ y := by
  rw [thE, smul_dotProduct, smul_eq_mul]; exact mul_nonneg (inv_pos.2 (th_pos ha R l)).le (hy _)

theorem thM_pos (R : RlzJ C H s u f) (l : L) : 1 ≤ thM C H u f a l := by
  have a1 := Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => th_nn ha R l fun n => (R.un n v).1
  have a2 := Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => th_nn ha R l fun n => (R.fn n v).1
  unfold thM; linarith

variable {μ : Type} [Fintype μ] {δ : ℝ}

theorem parE (R : RlzJ C H s u f) (d1 : δ ≤ 1 / 1000) {c : ℝ} {q : μ → ℝ} (c0 : 0 < c) (hc : ∀ l r, c * (thM C H u f a l * (1 + qr q r * qr q r)) ≤ δ) : ParJ δ C H s u (thE C H u a) c q := by
  have td : ∀ l y, thE C H u a l ⬝ᵥ y = (H (C.Hv (C.e0 l) (C.ax _ (a l))) ⬝ᵥ u (C.e1 l))⁻¹ * (H (C.Hv (C.e0 l) (C.ax _ (a l))) ⬝ᵥ y) := fun l y => by rw [thE, smul_dotProduct, smul_eq_mul]
  refine ⟨fun l => ?_, fun l => ?_, fun l r y h1 => ?_, fun l y h1 h2 h3 => ?_, c0⟩
  · rw [td, (R.un _ _).2.2 ⟨_, rfl⟩, mul_zero]
  · rw [td]; exact inv_mul_cancel₀ (th_pos ha R l).ne'
  · have t0 := th_nn ha R l h1
    have n1 : ∀ v, 0 ≤ thE C H u a l ⬝ᵥ u v := fun v => th_nn ha R l fun n => (R.un n v).1
    have n2 : ∀ v, 0 ≤ thE C H u a l ⬝ᵥ f v := fun v => th_nn ha R l fun n => (R.fn n v).1
    have qq := pos_lowE R (thM C H u f a l • s - thE C H u a l) (c := 0) (fun v => by
        rw [sub_dotProduct, smul_dotProduct, R.us, smul_eq_mul]
        have := Finset.single_le_sum (fun v _ => n1 v) (Finset.mem_univ v)
        have := Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => n2 v
        unfold thM; linarith) (fun w => by
        rw [sub_dotProduct, smul_dotProduct, R.fs, smul_eq_mul]
        have := Finset.single_le_sum (fun v _ => n2 v) (Finset.mem_univ w)
        have := Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => n1 v
        unfold thM; linarith) h1
    rw [zero_mul, sub_dotProduct, smul_dotProduct, smul_eq_mul] at qq
    have s0 : 0 ≤ s ⬝ᵥ y := by
      by_cases y0 : y = 0
      · rw [y0, dotProduct_zero]
      · exact (R.s_pos h1 y0).le
    have M1 := thM_pos ha R l
    have aq : |qr q r| ≤ 1 + qr q r * qr q r := by rcases abs_cases (qr q r) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [sq_nonneg (qr q r - 1), sq_nonneg (qr q r + 1)]
    have main : |c * qr q r * (thE C H u a l ⬝ᵥ y)| ≤ δ * (s ⬝ᵥ y) := by
      rw [abs_mul, abs_mul, abs_of_pos c0, abs_of_nonneg t0]
      calc c * |qr q r| * (thE C H u a l ⬝ᵥ y) ≤ c * (1 + qr q r * qr q r) * (thM C H u f a l * (s ⬝ᵥ y)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left aq c0.le) (by linarith) t0 (mul_nonneg c0.le ((abs_nonneg _).trans aq))
        _ = (c * (thM C H u f a l * (1 + qr q r * qr q r))) * (s ⬝ᵥ y) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hc l r) s0
    refine ⟨main, (le_abs_self _).trans (main.trans ?_)⟩
    have := mul_le_mul_of_nonneg_right d1 s0; linarith
  · rw [td] at h3
    obtain ⟨d, rfl⟩ := R.uk (C.e0 l) y fun m => by
      rcases (C.qp (C.e0 l)).cases (a l) m with rfl | ⟨i, rfl⟩
      · exact (mul_eq_zero.1 h3).resolve_left (inv_pos.2 (th_pos ha R l)).ne'
      · rw [C.qt, ha]; exact h1 i
    rw [dotProduct_smul, R.us, smul_eq_mul, mul_one] at h2
    rw [h2, zero_smul]

end one

section fam

variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {J : G → Type} [∀ v, Fintype (J v)] {C : CombJ D G N L B J}

variable {σ : Type} {E0 H0 : Finset (MvPolynomial σ ℚ)} {H : Basic E0 H0 → N → EV (D + 2)} {s : Basic E0 H0 → EV (D + 2)} {u : Basic E0 H0 → G → EV (D + 2)} {f : Basic E0 H0 → B → EV (D + 2)}

variable (Hr : ∀ n a, Reg E0 H0 fun y => H y n a) (sr : ∀ a, Reg E0 H0 fun y => s y a) (ur : ∀ v a, Reg E0 H0 fun y => u y v a) (fr : ∀ b a, Reg E0 H0 fun y => f y b a)

include Hr sr in
theorem Md_reg {e : Basic E0 H0 → ℝ} (er : Reg E0 H0 e) (e0 : ∀ y, 0 < e y) (v : G) (i j) : Reg E0 H0 fun y => Md C (H y) (s y) v (e y) i j := by
  refine Fin.lastCases ?_ (fun m => ?_) i
  · unfold Md; simp only [Fin.lastCases_last]; exact sr j
  · unfold Md; simp only [Fin.lastCases_castSucc]; exact (Reg.inv er fun y => (e0 y).ne').mul (Hr _ _)

include Hr sr in
theorem Kb_reg (R : ∀ y, RlzJ C (H y) (s y) (u y) (f y)) (v : G) {t : Basic E0 H0 → EV (D + 2)} (tr : ∀ a, Reg E0 H0 fun y => t y a) : Reg E0 H0 fun y => Kb C (H y) (s y) v (t y) := by
  have h : ∀ i, Reg E0 H0 fun y => dc C (H y) (s y) v (t y) i := fun i =>
    Reg.dot tr fun j => Reg.iv (Md_reg Hr sr Reg.one (fun _ => one_pos) v) (fun y => (R y).Md_det v one_ne_zero) j i
  exact (by simpa using Reg.const (E := E0) (H := H0) ((D : ℚ) + 5) : Reg E0 H0 fun _ => ((D : ℝ) + 5)).add (Reg.sum _ fun i => (h i).mul (h i))

include Hr sr ur fr in
/-- THE CUT DEPTH e -/
theorem depth_e (R : ∀ y, RlzJ C (H y) (s y) (u y) (f y)) : ∃ e : Basic E0 H0 → ℝ, Reg E0 H0 e ∧ ∀ y, 0 < e y ∧ e y ≤ 1 ∧ SmJ C (H y) (s y) (f y) (e y) := by
  classical
  have Kn := fun v n => Kb_reg Hr sr R v (Hr n)
  have k120 : ∀ {g : Basic E0 H0 → ℝ}, Reg E0 H0 g → Reg E0 H0 fun y => 120 * g y := fun h => (by simpa using Reg.const (E := E0) (H := H0) 120 : Reg E0 H0 fun _ => (120 : ℝ)).mul h
  have Kp : ∀ y v t, 0 < 120 * Kb C (H y) (s y) v t := fun y v t => by have := Kb_ge (C := C) (H := H y) (s := s y) v t; linarith
  have Lr : ∀ l {z : Basic E0 H0 → EV (D + 2)}, (∀ a, Reg E0 H0 fun y => z y a) → ∀ a, Reg E0 H0 fun y => Le C (H y) l (z y) a := fun l z hz a => by
    have : (fun y => Le C (H y) l (z y) a) = fun y => z y a + ∑ i, H y (C.tri l i) a := by funext y; simp [Le]
    rw [this]; exact (hz a).add (Reg.sum _ fun i => Hr _ _)
  have d60 : ∀ {g : Basic E0 H0 → ℝ}, Reg E0 H0 g → Reg E0 H0 fun y => g y / 60 := fun h => h.div (by simpa using Reg.const (E := E0) (H := H0) 60 : Reg E0 H0 fun _ => (60 : ℝ)) fun _ => by norm_num
  let g : (G × N ⊕ L × B) ⊕ ((L × N) × G ⊕ (L × N) × B) → Basic E0 H0 → ℝ := fun i y => match i with
    | .inl (.inl (v, n)) => if ∀ m, C.Hv v m ≠ n then (H y n ⬝ᵥ u y v) / (120 * Kb C (H y) (s y) v (H y n)) else 1
    | .inl (.inr (l, b)) => (Le C (H y) l 0 ⬝ᵥ f y b) / 60
    | .inr (.inl ((l, n), v)) => if offE C l n then (Le C (H y) l (H y n) ⬝ᵥ u y v) / 60 else 1
    | .inr (.inr ((l, n), b)) => if offE C l n then (Le C (H y) l (H y n) ⬝ᵥ f y b) / 60 else 1
  have gr : ∀ i, Reg E0 H0 (g i) := by
    rintro ((⟨v, n⟩ | ⟨l, b⟩) | (⟨⟨l, n⟩, v⟩ | ⟨⟨l, n⟩, b⟩)) <;> simp only [g]
    · split_ifs
      · exact (Reg.dot (Hr n) (ur v)).div (k120 (Kn v n)) fun y => (Kp _ _ _).ne'
      · exact Reg.one
    · exact d60 (Reg.dot (Lr l (z := fun _ => 0) fun _ => Reg.zero) (fr b))
    · split_ifs
      · exact d60 (Reg.dot (Lr l (Hr n)) (ur v))
      · exact Reg.one
    · split_ifs
      · exact d60 (Reg.dot (Lr l (Hr n)) (fr b))
      · exact Reg.one
  have g0 : ∀ i y, 0 < g i y := by
    rintro ((⟨v, n⟩ | ⟨l, b⟩) | (⟨⟨l, n⟩, v⟩ | ⟨⟨l, n⟩, b⟩)) y <;> simp only [g]
    · split_ifs with q
      · exact div_pos (lt_of_le_of_ne ((R y).un n v).1 fun e => by obtain ⟨m, hm⟩ := ((R y).un n v).2.1 e.symm; exact q m hm) (Kp _ _ _)
      · exact one_pos
    · exact div_pos ((Le_pos (R y) l).1 b) (by norm_num)
    · split_ifs with q
      · exact div_pos (((Le_pos (R y) l).2 n q).1 v) (by norm_num)
      · exact one_pos
    · split_ifs with q
      · exact div_pos (((Le_pos (R y) l).2 n q).2 b) (by norm_num)
      · exact one_pos
  obtain ⟨e, er, he⟩ := fam_low g gr g0
  refine ⟨e, er, fun y => ⟨(he y).1, (he y).2.1, smE (R y) (he y).1 (fun v n q => ?_) (fun l b => ?_) (fun l n q v => ?_) (fun l n q b => ?_)⟩⟩
  · have := (he y).2.2 (.inl (.inl (v, n))); simp only [g] at this
    rw [ite_eq_left q, lt_div_iff₀ (Kp _ _ _)] at this; exact this.le
  · have := (he y).2.2 (.inl (.inr (l, b))); simp only [g] at this; linarith
  · have := (he y).2.2 (.inr (.inl ((l, n), v))); simp only [g] at this; rw [ite_eq_left q] at this; linarith
  · have := (he y).2.2 (.inr (.inr ((l, n), b))); simp only [g] at this; rw [ite_eq_left q] at this; linarith

variable {a : ∀ l, J (C.e0 l)} (ha : ∀ l, C.ed (C.e0 l) (a l) = l)

include ha Hr ur in
theorem th_reg (R : ∀ y, RlzJ C (H y) (s y) (u y) (f y)) (l : L) (i : Fin (D + 2)) : Reg E0 H0 fun y => thE C (H y) (u y) a l i :=
  (Reg.inv (Reg.dot (Hr _) (ur _)) fun y => (th_pos ha (R y) l).ne').mul (Hr _ _)

include ha Hr sr ur fr in
/-- THE SPREAD c of the cuts -/
theorem depth_c {μ : Type} [Fintype μ] {δ : ℝ} (d0 : 0 < δ) (d1 : δ ≤ 1 / 1000) (R : ∀ y, RlzJ C (H y) (s y) (u y) (f y)) {q : Basic E0 H0 → μ → ℝ} (qrg : ∀ m, Reg E0 H0 fun y => q y m) {ε : G → ℝ} (ε0 : ∀ v, 0 < ε v) :
    ∃ c : Basic E0 H0 → ℝ, Reg E0 H0 c ∧ ∀ y, 0 < c y ∧ ParJ δ C (H y) (s y) (u y) (thE C (H y) (u y) a) (c y) (q y) ∧ ∀ v l r, c y * (Kb C (H y) (s y) v (thE C (H y) (u y) a l) * (1 + qr (q y) r * qr (q y) r)) < ε v := by
  have Tr := th_reg Hr ur ha R
  have Qr : ∀ r, Reg E0 H0 fun y => qr (q y) r := by
    rintro (i | m)
    · fin_cases i
      · exact Reg.zero
      · exact Reg.one
      · have := Reg.const (E := E0) (H := H0) 2; exact_mod_cast this
    · exact qrg m
  have Qs : ∀ r, Reg E0 H0 fun y => 1 + qr (q y) r * qr (q y) r := fun r => Reg.one.add ((Qr r).mul (Qr r))
  have Qp : ∀ y r, 0 < 1 + qr (q y) r * qr (q y) r := fun y r => by have := mul_self_nonneg (qr (q y) r); linarith
  have Mr : ∀ l, Reg E0 H0 fun y => thM C (H y) (u y) (f y) a l := fun l =>
    (Reg.one.add (Reg.sum _ fun v => Reg.dot (Tr l) (ur v))).add (Reg.sum _ fun w => Reg.dot (Tr l) (fr w))
  have Mp : ∀ y l, 0 < thM C (H y) (u y) (f y) a l := fun y l => lt_of_lt_of_le one_pos (thM_pos ha (R y) l)
  have Kp : ∀ y v t, 0 < Kb C (H y) (s y) v t := fun y v t => by have := Kb_ge (C := C) (H := H y) (s := s y) v t; linarith
  obtain ⟨δ', h1, h2⟩ := exists_rat_btwn d0
  choose ε' h3 h4 using fun v => exists_rat_btwn (ε0 v)
  let g : (L × (Fin 3 ⊕ μ)) ⊕ ((G × L) × (Fin 3 ⊕ μ)) → Basic E0 H0 → ℝ := fun i y => match i with
    | .inl (l, r) => (δ' : ℝ) / (thM C (H y) (u y) (f y) a l * (1 + qr (q y) r * qr (q y) r))
    | .inr ((v, l), r) => (ε' v : ℝ) / (Kb C (H y) (s y) v (thE C (H y) (u y) a l) * (1 + qr (q y) r * qr (q y) r))
  obtain ⟨c, cr, hc⟩ := fam_low g (by
    rintro (⟨l, r⟩ | ⟨⟨v, l⟩, r⟩)
    · exact (Reg.const δ').div ((Mr l).mul (Qs r)) fun y => (mul_pos (Mp y l) (Qp y r)).ne'
    · exact (Reg.const (ε' v)).div ((Kb_reg Hr sr R v (Tr l)).mul (Qs r)) fun y => (mul_pos (Kp y v _) (Qp y r)).ne') (by
    rintro (⟨l, r⟩ | ⟨⟨v, l⟩, r⟩) y
    · exact div_pos (by exact_mod_cast h1) (mul_pos (Mp y l) (Qp y r))
    · exact div_pos (by exact_mod_cast h3 v) (mul_pos (Kp y v _) (Qp y r)))
  refine ⟨c, cr, fun y => ⟨(hc y).1, parE ha (R y) d1 (hc y).1 fun l r => ?_, fun v l r => ?_⟩⟩
  · have := (hc y).2.2 (.inl (l, r)); simp only [g] at this
    rw [lt_div_iff₀ (mul_pos (Mp y l) (Qp y r))] at this; linarith
  · have := (hc y).2.2 (.inr ((v, l), r)); simp only [g] at this
    rw [lt_div_iff₀ (mul_pos (Kp y v _) (Qp y r))] at this; linarith [h4 v]

end fam

end PT4.Jc
