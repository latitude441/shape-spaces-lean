/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.FrameClasses

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`Tr W l q p`: four points p_0..p_3 of a 4-space W on l = 1, and three forms q_0, q_1, q_2 with q_i = 0 on p_0..p_i and q_i > 0 on p_(i+1)..p_3. `df p` = (p_1-p_0, p_2-p_0, p_3-p_0).

Triangular lists of four points.
The matrix (q_i(p_j)) is triangular with a positive diagonal, so p is a basis and the coefficients are read off from the forms, from the last one to the first. `tr_sim`: replace the points one after the other. `Tr.flip`: w = c_j p_j + c_(j+1) p_(j+1) + (points before j); q_j(w) > 0 gives c_(j+1) > 0; r(w) = 0 gives c_j < 0. For the point p_0 use the origin p_1 (`df1`), a constant change with determinant 1.

Notes on the statements. Elementary linear algebra for families; the coefficients are not asked to be in the class here, `sim_col` gives that. No cited theorem.

=== STATEMENTS
* Tr, df, pt_step, tr_sim, flip : Triangular lists of four points. `Tr W l q p`: four points p_0..p_3 of a 4-space W on l = 1, and three forms q_0, q_1, q_2 with q_i = 0 on p_0..p_i and q_i > 0 on p_(i+1)..p_3. `df p` = (p_1-p_0, p_2-p_0, p_3-p_0).
* val : The values of the forms at a combination
* coef : Two lists for the same forms that differ at one place: the coefficient is positive
-/

/-! # Two facets joint: triangular

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false

namespace PT4.Jl

open PT4.Dm PT4.Jc PT4.Fp PT4.Jf

/-- the three difference vectors -/
def df (p : Fin 4 → EV 5) : Fin 3 → EV 5 := ![p 1 - p 0, p 2 - p 0, p 3 - p 0]

/-- the same with p 1 as origin -/
def df1 (p : Fin 4 → EV 5) : Fin 3 → EV 5 := ![p 1 - p 0, p 2 - p 1, p 3 - p 1]

theorem df_li {p : Fin 4 → EV 5} (h : LinearIndependent ℝ p) : LinearIndependent ℝ (df p) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro c hc
  have := h ![-(c 0 + c 1 + c 2), c 0, c 1, c 2] (by
    rw [Fin.sum_univ_three] at hc; rw [Fin.sum_univ_four]
    have hc : c 0 • (p 1 - p 0) + c 1 • (p 2 - p 0) + c 2 • (p 3 - p 0) = 0 := hc
    show (-(c 0 + c 1 + c 2)) • p 0 + c 0 • p 1 + c 1 • p 2 + c 2 • p 3 = 0
    rw [← hc]; module)
  intro i; fin_cases i; exacts [this 1, this 2, this 3]

theorem df1_li {p : Fin 4 → EV 5} (h : LinearIndependent ℝ p) : LinearIndependent ℝ (df1 p) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro c hc
  have := h ![-c 0, c 0 - c 1 - c 2, c 1, c 2] (by
    rw [Fin.sum_univ_three] at hc; rw [Fin.sum_univ_four]
    have hc : c 0 • (p 1 - p 0) + c 1 • (p 2 - p 1) + c 2 • (p 3 - p 1) = 0 := hc
    show (-c 0) • p 0 + (c 0 - c 1 - c 2) • p 1 + c 1 • p 2 + c 2 • p 3 = 0
    rw [← hc]; module)
  have t1 : c 1 = 0 := this 2
  have t2 : c 2 = 0 := this 3
  have t0 : -c 0 = 0 := this 0
  intro i; fin_cases i; exacts [neg_eq_zero.1 t0, t1, t2]

section

variable {S : Type} {F : Set (S → ℝ)} {G : Set (I × S → ℝ)}

theorem df_cv (hF : FunCls F) {p : S → Fin 4 → EV 5} (pr : ∀ i, CV F fun y => p y i) (i) : CV F fun y => df (p y) i := by
  fin_cases i <;> exact CV.sub hF (pr _) (pr _)

theorem df1_cv (hF : FunCls F) {p : S → Fin 4 → EV 5} (pr : ∀ i, CV F fun y => p y i) (i) : CV F fun y => df1 (p y) i := by
  fin_cases i <;> exact CV.sub hF (pr _) (pr _)

theorem df_df1 (h : HC F G) (p : S → Fin 4 → EV 5) : Sim G (fun y => df (p y)) fun y => df1 (p y) := by
  have o := cls_one h.hG
  have z := cls_zero h.hG
  have t := cls_sub h.hG z h.tm
  refine ⟨(1 : ℝ), Or.inl rfl, fun _ => !![1, 0 - 1, 0 - 1; 0, 1, 0; 0, 0, 1], ⟨fun x => !![1, 0 - x.1, 0 - x.1; 0, 1, 0; 0, 0, 1], fun i j => ?_, fun _ => by simp [det_fin_three], fun _ => ?_, fun _ => by simp⟩, fun y j => ?_⟩
  · fin_cases i <;> fin_cases j
    exacts [o, t, t, z, o, z, z, z, o]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Js]
  · fin_cases j <;> simp [df, df1, Fin.sum_univ_three]

/-- ONE POINT CHANGES: the new point is an affine combination with a coefficient of one sign at the old point -/
theorem pt_step (h : HC F G) {p p' : S → Fin 4 → EV 5} (pr : ∀ i, CV F fun y => p y i) (pr' : ∀ i, CV F fun y => p' y i) (li : ∀ y, LinearIndependent ℝ (p y)) (j : Fin 4) (ij : ∀ y i, i ≠ j → p' y i = p y i) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hc : ∀ y, ∃ c : Fin 4 → ℝ, p' y j = ∑ i, c i • p y i ∧ ∑ i, c i = 1 ∧ 0 < e * c j) : Sim G (fun y => df (p y)) fun y => df (p' y) := by
  by_cases j0 : j = 0
  · subst j0
    refine (df_df1 h p).trans h.hG (Sim.trans h.hG ?_ ((df_df1 h p').symm h.hG))
    refine sim_col h (df1_cv h.hF pr) (df1_cv h.hF pr') (fun y => df1_li (li y)) 0 (fun y i hi => ?_) he fun y => ?_
    · have := ij y 1 (by decide); have := ij y 2 (by decide); have := ij y 3 (by decide)
      fin_cases i; exacts [absurd rfl hi, by simp [df1, *], by simp [df1, *]]
    · obtain ⟨c, c1, c2, c3⟩ := hc y
      refine ⟨![c 0, -c 2, -c 3], ?_, c3⟩
      rw [Fin.sum_univ_four] at c1 c2
      rw [Fin.sum_univ_three]
      show p' y 1 - p' y 0 = c 0 • (p y 1 - p y 0) + (-c 2) • (p y 2 - p y 1) + (-c 3) • (p y 3 - p y 1)
      rw [ij y 1 (by decide), c1]
      have : c 1 = 1 - c 0 - c 2 - c 3 := by linarith
      rw [this]; module
  · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 j0
    have r : ∀ (q : Fin 4 → EV 5) (i : Fin 3), df q i = q i.succ - q 0 := fun q i => by fin_cases i <;> rfl
    refine sim_col h (df_cv h.hF pr) (df_cv h.hF pr') (fun y => df_li (li y)) j' (fun y i hi => ?_) he fun y => ?_
    · rw [r, r, ij y i.succ (fun q => hi (Fin.succ_injective _ q)), ij y 0 (Fin.succ_ne_zero _).symm]
    · obtain ⟨c, c1, c2, c3⟩ := hc y
      refine ⟨fun i => c i.succ, ?_, c3⟩
      rw [r, ij y 0 (Fin.succ_ne_zero _).symm, c1]
      simp only [r, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [Fin.sum_univ_succ] at c2 ⊢
      have : ∑ i : Fin 3, c i.succ = 1 - c 0 := by linarith
      rw [this]; module

end

/-- the points p lie in W, on l = 1, and the form q i is 0 at p j for j <= i and positive for j > i -/
structure Tr (W : Submodule ℝ (EV 5)) (l : EV 5) (q : Fin 3 → EV 5) (p : Fin 4 → EV 5) : Prop where
  mem : ∀ j, p j ∈ W
  one : ∀ j, l ⬝ᵥ p j = 1
  z : ∀ (i : Fin 3) (j : Fin 4), j ≤ i.castSucc → q i ⬝ᵥ p j = 0
  pos : ∀ (i : Fin 3) (j : Fin 4), i.castSucc < j → 0 < q i ⬝ᵥ p j

section

variable {W : Submodule ℝ (EV 5)} {l : EV 5} {q : Fin 3 → EV 5} {p : Fin 4 → EV 5}

/-- the values of the forms at a combination -/
theorem Tr.val (T : Tr W l q p) (c : Fin 4 → ℝ) : l ⬝ᵥ (∑ i, c i • p i) = c 0 + c 1 + c 2 + c 3 ∧ q 0 ⬝ᵥ (∑ i, c i • p i) = c 1 * (q 0 ⬝ᵥ p 1) + c 2 * (q 0 ⬝ᵥ p 2) + c 3 * (q 0 ⬝ᵥ p 3) ∧
    q 1 ⬝ᵥ (∑ i, c i • p i) = c 2 * (q 1 ⬝ᵥ p 2) + c 3 * (q 1 ⬝ᵥ p 3) ∧ q 2 ⬝ᵥ (∑ i, c i • p i) = c 3 * (q 2 ⬝ᵥ p 3) := by
  simp only [Fin.sum_univ_four, dotProduct_add, dotProduct_smul, smul_eq_mul, T.one, T.z 0 0 (by decide), T.z 1 0 (by decide), T.z 1 1 (by decide), T.z 2 0 (by decide), T.z 2 1 (by decide), T.z 2 2 (by decide)]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem Tr.li (T : Tr W l q p) : LinearIndependent ℝ p := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨h, h0, h1, h2⟩ := T.val c
  rw [hc, dotProduct_zero] at h h0 h1 h2
  have c3 : c 3 = 0 := (mul_eq_zero.1 h2.symm).resolve_right (T.pos 2 3 (by decide)).ne'
  rw [c3, zero_mul, add_zero] at h1
  have c2 : c 2 = 0 := (mul_eq_zero.1 h1.symm).resolve_right (T.pos 1 2 (by decide)).ne'
  rw [c3, c2, zero_mul, zero_mul, add_zero, add_zero] at h0
  have c1 : c 1 = 0 := (mul_eq_zero.1 h0.symm).resolve_right (T.pos 0 1 (by decide)).ne'
  intro i; fin_cases i; exacts [by show c 0 = 0; linarith, c1, c2, c3]

theorem Tr.exp (T : Tr W l q p) (hW : finrank ℝ W = 4) {w : EV 5} (hw : w ∈ W) : ∃ c : Fin 4 → ℝ, w = ∑ i, c i • p i := by
  have e : Submodule.span ℝ (Set.range p) = W := Submodule.eq_of_le_of_finrank_eq (by rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact T.mem i) (by rw [finrank_span_eq_card T.li, hW, Fintype.card_fin])
  rw [← e] at hw
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hw
  exact ⟨c, hc.symm⟩

/-- two lists for the same forms that differ at one place: the coefficient is positive -/
theorem Tr.coef (T : Tr W l q p) (hW : finrank ℝ W = 4) {p' : Fin 4 → EV 5} (T' : Tr W l q p') (j : Fin 4) : ∃ c : Fin 4 → ℝ, p' j = ∑ i, c i • p i ∧ ∑ i, c i = 1 ∧ 0 < 1 * c j := by
  have k3 : ∀ j : Fin 4, j ≠ 3 → j ≤ (2 : Fin 3).castSucc := by decide
  have k2 : ∀ j : Fin 4, j ≠ 3 → j ≠ 2 → j ≤ (1 : Fin 3).castSucc := by decide
  obtain ⟨c, hc⟩ := T.exp hW (T'.mem j)
  obtain ⟨h, h0, h1, h2⟩ := T.val c
  rw [← hc] at h h0 h1 h2
  rw [T'.one] at h
  have a01 := T.pos 0 1 (by decide); have a12 := T.pos 1 2 (by decide); have a23 := T.pos 2 3 (by decide)
  refine ⟨c, hc, by rw [Fin.sum_univ_four]; exact h.symm, ?_⟩
  rw [one_mul]
  have z3 : j ≠ 3 → c 3 = 0 := fun hj => by
    rw [T'.z 2 j (k3 j hj)] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_right a23.ne'
  have z2 : j ≠ 3 → j ≠ 2 → c 2 = 0 := fun hj hj' => by
    rw [T'.z 1 j (k2 j hj hj'), z3 hj, zero_mul, add_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right a12.ne'
  fin_cases j
  · have h0' : q 0 ⬝ᵥ p' 0 = _ := h0; rw [T'.z 0 0 (by decide), z3 (by decide), z2 (by decide) (by decide), zero_mul, zero_mul, add_zero, add_zero] at h0'
    have c1 := (mul_eq_zero.1 h0'.symm).resolve_right a01.ne'
    show 0 < c 0
    rw [z3 (by decide), z2 (by decide) (by decide), c1] at h; linarith
  · rw [z3 (by decide), z2 (by decide) (by decide), zero_mul, zero_mul, add_zero, add_zero] at h0
    exact pos_of_mul_pos_left (h0 ▸ T'.pos 0 1 (by decide)) a01.le
  · rw [z3 (by decide), zero_mul, add_zero] at h1
    exact pos_of_mul_pos_left (h1 ▸ T'.pos 1 2 (by decide)) a12.le
  · exact pos_of_mul_pos_left (h2 ▸ T'.pos 2 3 (by decide)) a23.le

/-- THE FLIP: at the place j = 0, 1 or 2 the new point w is on the other side: r is a form that is 0 at the points before j and at w, positive at the points from j on, and w is 0 for the later forms, positive for q j. The coefficient is negative -/
theorem Tr.flip (T : Tr W l q p) (hW : finrank ℝ W = 4) (j : Fin 3) {w r : EV 5} (hw : w ∈ W) (w1 : l ⬝ᵥ w = 1) (wz : ∀ i, j < i → q i ⬝ᵥ w = 0) (wp : 0 < q j ⬝ᵥ w) (rz : ∀ i : Fin 4, i < j.castSucc → r ⬝ᵥ p i = 0) (rp : ∀ i : Fin 4, j.castSucc ≤ i → 0 < r ⬝ᵥ p i) (rw0 : r ⬝ᵥ w = 0) :
    ∃ c : Fin 4 → ℝ, w = ∑ i, c i • p i ∧ ∑ i, c i = 1 ∧ 0 < (-1) * c j.castSucc := by
  obtain ⟨c, hc⟩ := T.exp hW hw
  obtain ⟨h, h0, h1, h2⟩ := T.val c
  rw [← hc] at h h0 h1 h2
  rw [w1] at h
  have a01 := T.pos 0 1 (by decide); have a12 := T.pos 1 2 (by decide); have a23 := T.pos 2 3 (by decide)
  have hr : 0 = c 0 * (r ⬝ᵥ p 0) + c 1 * (r ⬝ᵥ p 1) + c 2 * (r ⬝ᵥ p 2) + c 3 * (r ⬝ᵥ p 3) := by
    rw [← rw0, hc]; simp only [Fin.sum_univ_four, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have fin : ∀ {x y a b : ℝ}, 0 < a → 0 < b → 0 < y → 0 = x * a + y * b → 0 < (-1) * x := fun {x y a b} ha hb hy e => by
    by_contra k; push Not at k; nlinarith [mul_nonneg (by linarith : 0 ≤ x) ha.le, mul_pos hy hb]
  refine ⟨c, hc, by rw [Fin.sum_univ_four]; exact h.symm, ?_⟩
  fin_cases j
  · have c3 : c 3 = 0 := by rw [wz 2 (by decide)] at h2; exact (mul_eq_zero.1 h2.symm).resolve_right a23.ne'
    have c2 : c 2 = 0 := by rw [wz 1 (by decide), c3, zero_mul, add_zero] at h1; exact (mul_eq_zero.1 h1.symm).resolve_right a12.ne'
    rw [c3, c2, zero_mul, zero_mul, add_zero, add_zero] at h0 hr
    exact fin (rp 0 (by decide)) (rp 1 (by decide)) (pos_of_mul_pos_left (h0 ▸ wp) a01.le) hr
  · have c3 : c 3 = 0 := by rw [wz 2 (by decide)] at h2; exact (mul_eq_zero.1 h2.symm).resolve_right a23.ne'
    rw [c3, zero_mul, add_zero] at h1 hr
    rw [rz 0 (by decide), mul_zero, zero_add] at hr
    exact fin (rp 1 (by decide)) (rp 2 (by decide)) (pos_of_mul_pos_left (h1 ▸ wp) a12.le) hr
  · rw [rz 0 (by decide), rz 1 (by decide), mul_zero, mul_zero, zero_add, zero_add] at hr
    exact fin (rp 2 (by decide)) (rp 3 (by decide)) (pos_of_mul_pos_left (h2 ▸ wp) a23.le) hr

end

section

variable {S : Type} {F : Set (S → ℝ)} {G : Set (I × S → ℝ)}

/-- TWO TRIANGULAR LISTS FOR THE SAME FORMS have similar frames -/
theorem tr_sim (h : HC F G) {W : S → Submodule ℝ (EV 5)} (hW : ∀ y, finrank ℝ (W y) = 4) {l : S → EV 5} {q : S → Fin 3 → EV 5} {p p' : S → Fin 4 → EV 5} (pr : ∀ i, CV F fun y => p y i) (pr' : ∀ i, CV F fun y => p' y i)
    (T : ∀ y, Tr (W y) (l y) (q y) (p y)) (T' : ∀ y, Tr (W y) (l y) (q y) (p' y)) : Sim G (fun y => df (p y)) fun y => df (p' y) := by
  let m : ℕ → S → Fin 4 → EV 5 := fun n y i => if i.1 < n then p' y i else p y i
  have mr : ∀ n i, CV F fun y => m n y i := fun n i => by by_cases k : i.1 < n; exacts [by simpa [m, k] using pr' i, by simpa [m, k] using pr i]
  have mT : ∀ n y, Tr (W y) (l y) (q y) (m n y) := fun n y => by
    refine ⟨fun j => ?_, fun j => ?_, fun i j hj => ?_, fun i j hj => ?_⟩ <;> by_cases k : j.1 < n
    exacts [by simpa [m, k] using (T' y).mem j, by simpa [m, k] using (T y).mem j, by simpa [m, k] using (T' y).one j, by simpa [m, k] using (T y).one j, by simpa [m, k] using (T' y).z i j hj, by simpa [m, k] using (T y).z i j hj, by simpa [m, k] using (T' y).pos i j hj, by simpa [m, k] using (T y).pos i j hj]
  have st : ∀ n : Fin 4, Sim G (fun y => df (m n.1 y)) fun y => df (m (n.1 + 1) y) := fun n =>
    pt_step h (mr _) (mr _) (fun y => (mT _ y).li) n (fun y i hi => by
      have : i.1 ≠ n.1 := fun q => hi (Fin.ext q)
      by_cases k : i.1 < n.1
      · simp [m, k, Nat.lt_succ_of_lt k]
      · have : ¬ i.1 < n.1 + 1 := by omega
        simp [m, k, this]) (.inl rfl) fun y => (mT _ y).coef (hW y) (mT _ y) n
  have e0 : m 0 = p := by funext y i; simp [m]
  have e4 : m 4 = p' := by funext y i; simp [m, i.2]
  have := ((st 0).trans h.hG (st 1)).trans h.hG ((st 2).trans h.hG (st 3))
  have : Sim G (fun y => df (m 0 y)) fun y => df (m 4 y) := this
  rwa [e0, e4] at this

end

end PT4.Jl
