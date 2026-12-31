/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyEveryType.Winlock
public import Library.FacetEveryType.Rank

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The rational window as a function of the vectors W, and its local lemmas.
`x4`: the vectors of the window for the numbers g (shape of the star) and the pins (u, z, q). `win4`: a family of good shapes with one lattice is a window. `x4_c`: the vectors are continuous in g. `loc1`: a form >= 0 on sides and rows sees at most one pin that serves a vector W. `pin_tab`, `x4_ne`: the pins have constant zeros; a form >= 0 on the window is a multiple of a point.
(`cap_near`) If a cap of the pin j is 0 at (p,r), then 9/10 (K (x - u))^2 <= 24 + 1/100, so K |x - u| < 6 <= K gap/4.

Notes on the statements. `Pn4` differs from `PT4.Pb.Pn4` only in the size of K: here K gap >= 30, K is the scale of the columns. No cited theorem.

=== STATEMENTS
* Pn4, x4, win4, loc1, pin_tab : The rational window as a function of the numbers g and of the pins (`Pn4`, `x4`), a family of good lists with one lattice gives a window (`win4`); the vectors are continuous in g; a form that is non-negative on sides and rows sees at most one pin that serves a vector (`loc1`); the zeros of the pins (`pin_tab`).
* w_pin : W o at the pin j
* col_near : a column is near its pin
-/

/-! # Facet family every type: windef

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module Matrix PT4.Arith PT4.Per

open PT4.Cls (gvec Inc1 PG sv sv_reg sv_cl T_A T_B T_C norm_form)

namespace PT4.Fm

open PT4.Fv (E5)

open PT4.Fk (dv dv_dot vd vd_apply)

open PT4.Fb hiding Dc ofs cx cl Ex Dp_T Dm_T cl_in cl_cases cl_le ofs_mono vp

open PT4.Pb (Wc4 Wv4 Wv4_eq Wv4_T gm4 Z4 a4 b4 Good4 Nm gm4_le gm4_cont Z4_cont a4_cont b4_cont Tch IsW side_btw PTab pnv pnv_T vd_ne)

variable {O : Type} {m : ℕ} {K γ : ℝ} {u z : Fin m → ℝ} {q : Fin m → Option O} {g g' : O → Fin 4 → ℝ}

structure Pn4 {O : Type} {m : ℕ} (K γ : ℝ) (u z : Fin m → ℝ) (q : Fin m → Option O) : Prop where
  γ0 : 0 < γ
  γ1 : γ ≤ 1
  K1 : 30 ≤ K * γ
  gap : ∀ i j, i < j → u i + γ ≤ u j
  z1 : ∀ j, |z j| ≤ 1 / 20
  so : ∀ j f, q j = some f → |u j ^ 2 - 1| ≤ 1 / 8
  no : ∀ j, q j = none → |u j ^ 2 - 1| ≤ 1 / 4 ∧ z j = 0
  four : ∀ o, ∃ j : Fin 4 → Fin m, (∀ i, q (j i) = some o) ∧ u (j 0) ≠ u (j 1) ∧ u (j 0) ≠ u (j 2) ∧ u (j 1) ≠ u (j 2) ∧ z (j 1) = z (j 0) ∧ z (j 2) = z (j 0) ∧ z (j 3) ≠ z (j 0)
  lo : ∃ j, -1 < u j ∧ u j < 0
  hi : ∃ j, 0 < u j ∧ u j < 1
  sep : ∀ i j : Fin m, q i ≠ none → q j ≠ none → (i : ℕ) + 1 ≠ j

noncomputable def x4 (K : ℝ) (u z : Fin m → ℝ) (q : Fin m → Option O) (g : O → Fin 4 → ℝ) : Nm m O → E5
  | .inr (.inr (.inr o)) => Wv4 (g o)
  | v => gvec (7 * m + 2) 17 (cl K u (a4 u z q g) (b4 u z q g)) (fun r => -8 + (r : ℝ)) (Sum.elim (Dc K u (a4 u z q g) (b4 u z q g)) fun o => Wc4 (g o)) v

theorem x4_eq (h : Good4 u z q g) (v) : x4 K u z q g v = gvec (7 * m + 2) 17 (cl K u (a4 u z q g) (b4 u z q g)) (fun r => -8 + (r : ℝ)) (Sum.elim (Dc K u (a4 u z q g) (b4 u z q g)) fun o => Wc4 (g o)) v := by
  rcases v with t | r | k | o
  · rfl
  · rfl
  · rfl
  · exact (Wv4_eq (h.g1 o)).symm

theorem Pn4.uu (P : Pn4 K γ u z q) (j : Fin m) : |u j| ≤ 3 / 2 ∧ |u j ^ 2 - 1| ≤ 1 / 4 := by
  have : |u j ^ 2 - 1| ≤ 1 / 4 := by
    rcases h : q j with _ | f
    · exact (P.no j h).1
    · exact (P.so j f h).trans (by norm_num)
  refine ⟨?_, this⟩
  have := abs_le.1 this
  exact abs_le_of_sq_le_sq (by linarith [this.2] : u j ^ 2 ≤ (3 / 2) ^ 2) (by norm_num)

theorem Pn4.Z_rg (P : Pn4 K γ u z q) (h : Good4 u z q g) (j : Fin m) : 35 / 2 ≤ Z4 u z q g j - 9 / 2 * |z j| ∧ Z4 u z q g j + 9 / 2 * |z j| ≤ 56 / 3 := by
  have z1 := P.z1 j
  obtain ⟨u1, u2⟩ := P.uu j
  unfold Z4
  rcases hq : q j with _ | f
  · have := (P.no j hq).2
    have a := abs_le.1 u2
    show 35 / 2 ≤ (19 - u j ^ 2 + 1 / 20 : ℝ) - _ ∧ (19 - u j ^ 2 + 1 / 20 : ℝ) + _ ≤ _
    rw [this, abs_zero]; constructor <;> linarith [a.1, a.2]
  · have a := abs_le.1 (P.so j f hq)
    have b := abs_le.1 (gm4_le (h.1 f) u1 u2 z1)
    show 35 / 2 ≤ 19 - u j ^ 2 - gm4 (g f) (u j) (z j) - _ ∧ 19 - u j ^ 2 - gm4 (g f) (u j) (z j) + _ ≤ _
    constructor <;> linarith [a.1, a.2, b.1, b.2]

theorem Pn4.ex (P : Pn4 K γ u z q) (h : Good4 u z q g) : Ex K γ u (a4 u z q g) (b4 u z q g) := by
  refine ⟨P.γ0, P.γ1, P.K1, P.gap, fun j => (P.uu j).1, fun j => ?_, fun j => ?_⟩
  · obtain ⟨h1, h2⟩ := P.Z_rg h j
    have z1 := P.z1 j
    have a1 := neg_abs_le (z j); have a2 := le_abs_self (z j)
    have p : 0 < 7 + z j := by linarith
    refine ⟨(le_div_iff₀ p).2 ?_, (div_le_iff₀ p).2 ?_⟩ <;> linarith
  · obtain ⟨h1, h2⟩ := P.Z_rg h j
    have z1 := P.z1 j
    have a1 := neg_abs_le (z j); have a2 := le_abs_self (z j)
    have p : 0 < 7 - z j := by linarith
    refine ⟨(le_div_iff₀ p).2 ?_, (div_le_iff₀ p).2 ?_⟩ <;> linarith

/-- W o at the pin j -/
theorem Pn4.w_pin (P : Pn4 K γ u z q) (h : Good4 u z q g) (j : Fin m) (o : O) : 0 ≤ T (pt (u j)) (z j, Z4 u z q g j) (Wv4 (g o)) ∧ (T (pt (u j)) (z j, Z4 u z q g j) (Wv4 (g o)) = 0 ↔ q j = some o) := by
  rw [Wv4_T]
  rcases hq : q j with _ | f
  · have b := abs_le.1 (gm4_le (h.1 o) (P.uu j).1 (P.uu j).2 (P.z1 j))
    have e : (pt (u j)).2 - 1 + ((z j, Z4 u z q g j).2 - 18) + g o 0 * (pt (u j)).1 + g o 1 * ((pt (u j)).2 - 1) + g o 2 * (z j, Z4 u z q g j).1 + g o 3 = 1 / 20 + gm4 (g o) (u j) (z j) := by
      simp only [pt, Z4, hq, gm4, Option.elim]; ring
    rw [e]
    have : 0 < 1 / 20 + gm4 (g o) (u j) (z j) := by linarith [b.1]
    exact ⟨this.le, fun k => absurd k this.ne', fun k => by simp at k⟩
  · have e : (pt (u j)).2 - 1 + ((z j, Z4 u z q g j).2 - 18) + g o 0 * (pt (u j)).1 + g o 1 * ((pt (u j)).2 - 1) + g o 2 * (z j, Z4 u z q g j).1 + g o 3 = gm4 (g o) (u j) (z j) - gm4 (g f) (u j) (z j) := by
      simp only [pt, Z4, hq, gm4, Option.elim]; ring
    rw [e]
    by_cases k : o = f
    · subst k; rw [sub_self]; exact ⟨le_rfl, fun _ => rfl, fun _ => rfl⟩
    · have := h.2 j f hq o k
      exact ⟨this.le, fun q => absurd q this.ne', fun q => absurd (Option.some.inj q).symm k⟩

theorem Pn4.m0 (P : Pn4 K γ u z q) : 0 < m := by obtain ⟨j, -⟩ := P.lo; exact j.pos

theorem Pn4.g_inj (P : Pn4 K γ u z q) (h : Good4 u z q g) : Function.Injective g := fun o o' e => by
  by_contra k
  obtain ⟨j, j1, -⟩ := P.four o
  have := h.2 _ _ (j1 0) o' (Ne.symm k)
  rw [e, sub_self] at this; exact lt_irrefl _ this

theorem Pn4.eq_ab (P : Pn4 K γ u z q) (j : Fin m) : Z4 u z q g j + (7 - a4 u z q g j) * z j - 7 * a4 u z q g j = 0 ∧ Z4 u z q g j - (7 - b4 u z q g j) * z j - 7 * b4 u z q g j = 0 := by
  have := abs_le.1 (P.z1 j)
  have p : 7 + z j ≠ 0 := by intro k; linarith [this.1]
  have p' : 7 - z j ≠ 0 := by intro k; linarith [this.2]
  constructor
  · unfold a4; field_simp; ring
  · unfold b4; field_simp; ring

theorem x4_span (P : Pn4 K γ u z q) (h : Good4 u z q g) (L : Dual ℝ E5) (hL : ∀ v, L (x4 K u z q g v) = 0) : L = 0 := by
  have m1 : 0 < m := by obtain ⟨j, -⟩ := P.lo; exact j.pos
  have : NeZero (7 * m + 2) := ⟨by omega⟩
  refine span0 (bare (n := 7 * m + 2) (m := 17) (by omega) (by norm_num) (P.ex h).inc (g := fun r : ℕ => -8 + (r : ℝ)) (fun i j ij _ => by simp only; have : (i : ℝ) < j := (by exact_mod_cast ij); linarith)) L ?_
  rintro (t | r | c)
  · exact hL (.inl t)
  · exact hL (.inr (.inl r))
  · exact c.elim

theorem win4 (P : Pn4 K γ u z q) {S : Type} (g : S → O → Fin 4 → ℝ) (hG : ∀ s, Good4 u z q (g s))
    (lat : ∀ s s', ∀ φ : Dual ℝ E5, (∀ v, 0 ≤ φ (x4 K u z q (g s) v)) → ∃ φ' : Dual ℝ E5, (∀ v, 0 ≤ φ' (x4 K u z q (g s') v)) ∧ ∀ v, φ' (x4 K u z q (g s') v) = 0 ↔ φ (x4 K u z q (g s) v) = 0) :
    Win (7 * m + 2) 17 (fun s => cl K u (a4 u z q (g s)) (b4 u z q (g s))) (fun r => -8 + (r : ℝ)) (fun s => Dc K u (a4 u z q (g s)) (b4 u z q (g s))) (fun s o => Wc4 (g s o)) (fun _ j => pt (u j)) (fun s j => (z j, Z4 u z q (g s) j)) (fun j k => k.1 = j) (fun j o => q j = some o) (fun j t => t = 7 * j + 2 ∨ t = 7 * j + 3) := by
  refine exp_winR P.m0 (fun s => P.ex (hG s)) (fun j => (P.z1 j).trans (by norm_num)) (fun s j => ?_) (fun s j => (P.eq_ab j).1) (fun s j => (P.eq_ab j).2) (fun s o i => ((hG s).1 o i).le) (fun s => P.g_inj (hG s)) (fun s j o => ?_) P.four (fun s s' φ h => ?_)
  · obtain ⟨h1, h2⟩ := P.Z_rg (hG s) j
    have := abs_nonneg (z j)
    constructor <;> linarith
  · rw [Wv4_eq ((hG s).g1 o)]; exact P.w_pin (hG s) j o
  · obtain ⟨φ', h1, h2⟩ := lat s s' φ (fun v => by rw [x4_eq (hG s)]; exact h v)
    exact ⟨φ', fun v => by rw [← x4_eq (hG s')]; exact h1 v, fun v => by rw [← x4_eq (hG s'), ← x4_eq (hG s)]; exact h2 v⟩

/-! ## Continuity -/
theorem Al_c : Continuous Al := by unfold Al; fun_prop

theorem Be_c : Continuous Be := by unfold Be; fun_prop

theorem er_c : Continuous er := by unfold er; exact continuous_const.sub (Be_c.div Al_c fun a => (Al0 a).ne')

theorem ofs4_cont (K : ℝ) (u z : Fin m → ℝ) (q : Fin m → Option O) (j : Fin m) (i : Fin 7) : Continuous fun g : O → Fin 4 → ℝ => ofs K (a4 u z q g j) (b4 u z q g j) i := by
  have ha := er_c.comp (a4_cont u z q j); have hb := er_c.comp (b4_cont u z q j)
  unfold ofs
  refine Continuous.div_const ?_ K
  fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const.mul hb
  · exact ha
  · exact continuous_const
  · exact continuous_const

theorem cl4_cont (K : ℝ) (u z : Fin m → ℝ) (q : Fin m → Option O) (t : ℕ) : Continuous fun g : O → Fin 4 → ℝ => cl K u (a4 u z q g) (b4 u z q g) t := by
  unfold cl Fb.bx
  split_ifs
  · exact continuous_const
  · exact continuous_const.add (ofs4_cont K u z q _ _)
  · exact continuous_const

theorem x4_cont (K : ℝ) (u z : Fin m → ℝ) (q : Fin m → Option O) (v) (i : Fin 5) : Continuous fun g : O → Fin 4 → ℝ => x4 K u z q g v i := by
  have hc := cl4_cont K u z q
  rcases v with t | r | ⟨j, _ | _⟩ | o
  · simp only [x4, gvec, side]
    have h1 := hc t.val; have h2 := hc (t.val + 1); have h3 := hc 0
    split_ifs <;> fin_cases i <;> dsimp <;> fun_prop
  · exact continuous_const
  · by_cases hK : K = 0
    · subst hK
      have hb := b4_cont u z q j
      have h1 : Continuous fun g : O → Fin 4 → ℝ => Al (b4 u z q g j) := Al_c.comp hb
      have h2 : Continuous fun g : O → Fin 4 → ℝ => Be (b4 u z q g j) := Be_c.comp hb
      have h3 : Continuous fun g : O → Fin 4 → ℝ => Be (b4 u z q g j) ^ 2 / (4 * Al (b4 u z q g j)) := (h2.pow 2).div (continuous_const.mul h1) fun g => by have := Al0 (b4 u z q g j); positivity
      simp only [x4, gvec, Sum.elim_inl, Ell.vec, Dc, mul_zero, zero_mul, div_zero, sub_zero]
      fin_cases i <;> dsimp <;> fun_prop
    · have hb := b4_cont u z q j
      have h1 : Continuous fun g : O → Fin 4 → ℝ => Al (b4 u z q g j) := Al_c.comp hb
      have h2 : Continuous fun g : O → Fin 4 → ℝ => Be (b4 u z q g j) := Be_c.comp hb
      show Continuous fun g : O → Fin 4 → ℝ => (Dc K u (a4 u z q g) (b4 u z q g) (j, false)).vec i
      simp only [Dm_v hK]
      fin_cases i <;> dsimp <;> fun_prop
  · by_cases hK : K = 0
    · subst hK
      have hb := a4_cont u z q j
      have h1 : Continuous fun g : O → Fin 4 → ℝ => Al (a4 u z q g j) := Al_c.comp hb
      have h2 : Continuous fun g : O → Fin 4 → ℝ => Be (a4 u z q g j) := Be_c.comp hb
      have h3 : Continuous fun g : O → Fin 4 → ℝ => Be (a4 u z q g j) ^ 2 / (4 * Al (a4 u z q g j)) := (h2.pow 2).div (continuous_const.mul h1) fun g => by have := Al0 (a4 u z q g j); positivity
      simp only [x4, gvec, Sum.elim_inl, Ell.vec, Dc, mul_zero, zero_mul, div_zero, sub_zero]
      fin_cases i <;> dsimp <;> fun_prop
    · have hb := a4_cont u z q j
      have h1 : Continuous fun g : O → Fin 4 → ℝ => Al (a4 u z q g j) := Al_c.comp hb
      have h2 : Continuous fun g : O → Fin 4 → ℝ => Be (a4 u z q g j) := Be_c.comp hb
      show Continuous fun g : O → Fin 4 → ℝ => (Dc K u (a4 u z q g) (b4 u z q g) (j, true)).vec i
      simp only [Dp_v hK]
      fin_cases i <;> dsimp <;> fun_prop
  · show Continuous fun g : O → Fin 4 → ℝ => Wv4 (g o) i
    simp only [Wv4]
    fin_cases i <;> dsimp <;> fun_prop

theorem x4_c (K : ℝ) (u z : Fin m → ℝ) (q : Fin m → Option O) : Continuous fun g : O → Fin 4 → ℝ => x4 K u z q g :=
  continuous_pi fun v => continuous_pi fun i => x4_cont K u z q v i

/-! ## A facet sees at most one pin -/
theorem cl_dep {a b a' b' : Fin m → ℝ} {t : ℕ} (h : ∀ j : Fin m, 1 ≤ t → t ≤ 7 * m → (t - 1) / 7 = (j : ℕ) → a j = a' j ∧ b j = b' j) : cl K u a b t = cl K u a' b' t := by
  unfold cl Fb.bx cx
  split_ifs with h1 h2
  · rfl
  · obtain ⟨e1, e2⟩ := h ⟨(t - 1) / 7, by omega⟩ (by omega) (by omega) rfl
    simp only [e1, e2]
  · rfl

theorem core_dep [NeZero (7 * m + 2)] (v : Nm m O) (hv : ¬ IsW v) (h : ∀ j, Tch v j → Z4 u z q g j = Z4 u z q g' j) : x4 K u z q g v = x4 K u z q g' v := by
  have ab : ∀ j, Tch v j → a4 u z q g j = a4 u z q g' j ∧ b4 u z q g j = b4 u z q g' j := fun j hj => by unfold a4 b4; rw [h j hj]; exact ⟨rfl, rfl⟩
  rcases v with t | r | ⟨j, s⟩ | o
  · have tl := ZMod.val_lt t
    have es : ∀ i, side (7 * m + 2) (cl K u (a4 u z q g) (b4 u z q g)) t.val i = side (7 * m + 2) (cl K u (a4 u z q g') (b4 u z q g')) t.val i := fun i => by
      unfold side
      by_cases k : t.val + 1 < 7 * m + 2
      · have e1 : cl K u (a4 u z q g) (b4 u z q g) t.val = cl K u (a4 u z q g') (b4 u z q g') t.val := cl_dep fun j h1 h2 h3 => ab j ⟨k, Or.inl ⟨h1, h3⟩⟩
        have e2 : cl K u (a4 u z q g) (b4 u z q g) (t.val + 1) = cl K u (a4 u z q g') (b4 u z q g') (t.val + 1) := cl_dep fun j h1 h2 h3 => ab j ⟨k, Or.inr ⟨by omega, by simpa using h3⟩⟩
        simp only [k, ite_true, e1, e2]
      · have e1 : cl K u (a4 u z q g) (b4 u z q g) t.val = cl K u (a4 u z q g') (b4 u z q g') t.val := cl_dep fun j h1 h2 h3 => by omega
        have e2 : cl K u (a4 u z q g) (b4 u z q g) 0 = cl K u (a4 u z q g') (b4 u z q g') 0 := cl_dep fun j h1 h2 h3 => by omega
        simp only [k, ite_false, e1, e2]
    show ![_, _, _, _, _] = ![_, _, _, _, _]
    rw [es, es, es]
  · rfl
  · obtain ⟨e1, e2⟩ := ab j rfl
    show (Dc K u _ _ (j, s)).vec = (Dc K u _ _ (j, s)).vec
    congr 1
    cases s
    · simp only [Dc, e2]
    · simp only [Dc, e1]
  · exact absurd trivial hv

/-- a column is near its pin -/
theorem col_near (P : Pn4 K γ u z q) (h : Good4 u z q g) {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ 7 * m) (j : Fin m) (hj : (t - 1) / 7 = j) : |cl K u (a4 u z q g) (b4 u z q g) t - u j| ≤ γ / 5 := by
  have := cl_in (K := K) (u := u) (a := a4 u z q g) (b := b4 u z q g) j ⟨(t - 1) % 7, by omega⟩
  have e : 7 * (j : ℕ) + (t - 1) % 7 + 1 = t := by omega
  simp only [e] at this
  rw [this, add_sub_cancel_left]
  exact (P.ex h).ofs_le j _

theorem cap_near (P : Pn4 K γ u z q) (h : Good4 u z q g) {p r : ℝ × ℝ} (hp : p.1 ^ 2 ≤ p.2) (hr : r.1 ^ 2 ≤ r.2) (k : Fin m × Bool) (e : T p r (Dc K u (a4 u z q g) (b4 u z q g) k).vec = 0) : |p.1 - u k.1| ≤ γ / 4 := by
  have E := P.ex h
  have K0 := E.K0; have K1 := E.K1; have g0 := E.γ0
  have key : (K * (p.1 - u k.1)) ^ 2 ≤ 28 := by
    obtain ⟨j, _ | _⟩ := k
    · rw [Dm_T E.Kn] at e
      have l := low_m (z := r.1) (E.rb j)
      have ql := qv_low (E.rb j) (21 / 20 * (K * (p.1 - u j)))
      have A := Al0 (b4 u z q g j)
      have : Al (b4 u z q g j) * (21 / 20 * (K * (p.1 - u j))) ^ 2 ≤ Al (b4 u z q g j) * ((21 / 20 * K) ^ 2 * (p.2 - 2 * u j * p.1 + u j ^ 2)) := by
        rw [← mul_assoc, mul_pow]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)) A.le
      unfold qv at ql
      have s0 := sq_nonneg (K * (p.1 - u j))
      show (K * (p.1 - u j)) ^ 2 ≤ 28
      nlinarith
    · rw [Dp_T E.Kn] at e
      have l := low_p (z := r.1) (E.ra j)
      have ql := qv_low (E.ra j) (K * (p.1 - u j))
      have A := Al0 (a4 u z q g j)
      have : Al (a4 u z q g j) * (K * (p.1 - u j)) ^ 2 ≤ Al (a4 u z q g j) * (K ^ 2 * (p.2 - 2 * u j * p.1 + u j ^ 2)) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)) A.le
      unfold qv at ql
      show (K * (p.1 - u j)) ^ 2 ≤ 28
      nlinarith
  refine abs_le_of_sq_le_sq ?_ (by linarith)
  have K2 : 0 < K ^ 2 := by positivity
  have : K ^ 2 * (p.1 - u k.1) ^ 2 ≤ K ^ 2 * (γ / 4) ^ 2 := by
    rw [← mul_pow, ← mul_pow]
    have : (30 / 4) ^ 2 ≤ (K * (γ / 4)) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    linarith
  exact le_of_mul_le_mul_left this K2

theorem loc [NeZero (7 * m + 2)] (P : Pn4 K γ u z q) (h : Good4 u z q g) {p r : ℝ × ℝ} (hp : p.1 ^ 2 ≤ p.2) (hr : r.1 ^ 2 ≤ r.2) (v v' : Nm m O) (j j' : Fin m) (hv : Tch v j) (hv' : Tch v' j')
    (e : T p r (x4 K u z q g v) = 0) (e' : T p r (x4 K u z q g v') = 0) : (j : ℕ) ≤ j' + 1 := by
  have g0 := P.γ0
  have inc := (P.ex h).inc
  have jm := j.2; have jm' := j'.2
  have ord : ∀ i i' : Fin m, u i ≤ u i' + γ * (9 / 10) → (i : ℕ) ≤ i' := fun i i' hh => by
    by_contra c
    have := P.gap i' i (by show (i' : ℕ) < i; omega); linarith
  -- a zero side
  have sd : ∀ t : ZMod (7 * m + 2), t.val + 1 < 7 * m + 2 → T p r (x4 K u z q g (.inl t)) = 0 → cl K u (a4 u z q g) (b4 u z q g) t.val ≤ p.1 ∧ p.1 ≤ cl K u (a4 u z q g) (b4 u z q g) (t.val + 1) := fun t ht e => by
    rw [x4_eq h, T_A] at e
    exact side_btw inc hp ht e
  have cp : ∀ k : Fin m × Bool, T p r (x4 K u z q g (.inr (.inr (.inl k)))) = 0 → |p.1 - u k.1| ≤ γ / 4 := fun k e => cap_near P h hp hr k e
  rcases v with t | _ | k | _
  · obtain ⟨t1, t2⟩ := hv
    obtain ⟨a1, a2⟩ := sd t t1 e
    rcases v' with t' | _ | k' | _
    · obtain ⟨t1', t2'⟩ := hv'
      obtain ⟨a1', a2'⟩ := sd t' t1' e'
      have : t.val ≤ t'.val + 1 := by
        by_contra c
        have := inc (t'.val + 1) t.val (by omega) (by omega); linarith
      omega
    · exact hv'.elim
    · have hv' : k'.1 = j' := hv'
      have c := abs_le.1 (cp k' e')
      rw [hv'] at c
      by_cases t0 : 1 ≤ t.val
      · have b := abs_le.1 (col_near P h (g := g) t0 (by omega) ⟨(t.val - 1) / 7, by omega⟩ rfl)
        have := ord ⟨(t.val - 1) / 7, by omega⟩ j' (by linarith [b.1, c.2])
        have : (t.val - 1) / 7 ≤ (j' : ℕ) := this
        omega
      · omega
    · exact hv'.elim
  · exact hv.elim
  · have hv : k.1 = j := hv
    have c := abs_le.1 (cp k e)
    rw [hv] at c
    rcases v' with t' | _ | k' | _
    · obtain ⟨t1', t2'⟩ := hv'
      obtain ⟨a1', a2'⟩ := sd t' t1' e'
      by_cases t0 : t'.val + 1 ≤ 7 * m
      · have b := abs_le.1 (col_near P h (g := g) (t := t'.val + 1) (by omega) t0 ⟨t'.val / 7, by omega⟩ (by simp))
        have := ord j ⟨t'.val / 7, by omega⟩ (by linarith [b.2, c.1])
        have : (j : ℕ) ≤ t'.val / 7 := this
        omega
      · omega
    · exact hv'.elim
    · have hv' : k'.1 = j' := hv'
      have c' := abs_le.1 (cp k' e')
      rw [hv'] at c'
      have := ord j j' (by linarith [c'.2, c.1])
      omega
    · exact hv'.elim
  · exact hv.elim

/-- ONE PIN IS SEEN -/
theorem loc1 [NeZero (7 * m + 2)] (P : Pn4 K γ u z q) (h : Good4 u z q g) {p r : ℝ × ℝ} (hp : p.1 ^ 2 ≤ p.2) (hr : r.1 ^ 2 ≤ r.2) :
    ∃ j0 : Fin m, ∀ v : Nm m O, ¬ IsW v → T p r (x4 K u z q g v) = 0 → ∀ g' g'' : O → Fin 4 → ℝ, (∀ o, q j0 = some o → gm4 (g' o) (u j0) (z j0) = gm4 (g'' o) (u j0) (z j0)) → x4 K u z q g' v = x4 K u z q g'' v := by
  by_cases k : ∃ j v, Tch v j ∧ T p r (x4 K u z q g v) = 0 ∧ q j ≠ none
  · obtain ⟨j0, v0, h1, h2, h3⟩ := k
    refine ⟨j0, fun v hv e g' g'' hg => core_dep v hv fun j hj => ?_⟩
    unfold Z4
    rcases hq : q j with _ | o
    · rfl
    · have : j = j0 := by
        have a := loc P h hp hr v v0 j j0 hj h1 e h2
        have b := loc P h hp hr v0 v j0 j h1 hj h2 e
        have s1 := P.sep j j0 (by rw [hq]; simp) h3
        have s2 := P.sep j0 j h3 (by rw [hq]; simp)
        exact Fin.ext (by omega)
      subst this
      show 19 - u j ^ 2 - gm4 (g' o) (u j) (z j) = 19 - u j ^ 2 - gm4 (g'' o) (u j) (z j)
      rw [hg o hq]
  · refine ⟨⟨0, P.m0⟩, fun v hv e g' g'' hg => core_dep v hv fun j hj => ?_⟩
    have : q j = none := by by_contra c; exact k ⟨j, v, hj, e, c⟩
    unfold Z4; rw [this]; rfl

/-! ## The pins have constant zeros -/
theorem pin_tab [NeZero (7 * m + 2)] (P : Pn4 K γ u z q) (h : Good4 u z q g) (j : Fin m) (v : Nm m O) :
    0 ≤ pnv (u j) (z j) (Z4 u z q g j) ⬝ᵥ x4 K u z q g v ∧ (pnv (u j) (z j) (Z4 u z q g j) ⬝ᵥ x4 K u z q g v = 0 ↔ PTab q j v) := by
  have W := win4 P (fun _ : Unit => g) (fun _ => h) fun _ _ φ hφ => ⟨φ, hφ, fun _ => Iff.rfl⟩
  rw [pnv_T]
  rcases v with t | r | k | o
  · have tl := ZMod.val_lt t
    rw [x4_eq h, T_A]
    refine ⟨(W.pA () j).1 _ tl, ?_⟩
    by_cases k : t.val + 1 < 7 * m + 2
    · exact (W.pz () j _ k).trans ⟨fun a => ⟨k, a⟩, fun a => a.2⟩
    · have : t.val = 7 * m + 2 - 1 := by omega
      rw [this]
      exact ⟨fun a => absurd a (W.pA () j).2.ne', fun a => by have : t.val + 1 < 7 * m + 2 := a.1; omega⟩
  · rw [x4_eq h, T_B]
    have := W.pB () j r.val (ZMod.val_lt r)
    exact ⟨this.le, fun a => absurd a this.ne', fun a => a.elim⟩
  · exact W.dj () j k
  · exact P.w_pin h j o

theorem x4_ne [NeZero (7 * m + 2)] (P : Pn4 K γ u z q) (h : Good4 u z q g) {n : E5} (n0 : n ≠ 0) (hn : ∀ v, 0 ≤ n ⬝ᵥ x4 K u z q g v) :
    ∃ (k : ℝ) (p r : ℝ × ℝ), 0 < k ∧ p.1 ^ 2 ≤ p.2 ∧ r.1 ^ 2 ≤ r.2 ∧ ∀ v, n ⬝ᵥ v = k * T p r v := by
  have hn3 : 3 ≤ 7 * m + 2 := by have := P.m0; omega
  have inc := (P.ex h).inc
  have g17 : Inc1 17 (fun r : ℕ => -8 + (r : ℝ)) := fun i j ij _ => by simp only; have : (i : ℝ) < j := (by exact_mod_cast ij); linarith
  have G := PT4.Fb.bare (n := 7 * m + 2) (m := 17) hn3 (by norm_num) inc g17
  have val : ∀ v, n ⬝ᵥ (gvec (7 * m + 2) 17 (cl K u (a4 u z q g) (b4 u z q g)) (fun r => -8 + (r : ℝ)) (fun c : Empty => c.elim) v) = n ⬝ᵥ x4 K u z q g (v.elim .inl (Sum.elim (.inr ∘ .inl) fun c => c.elim)) := by
    rintro (t | r | c)
    · rfl
    · rfl
    · exact c.elim
  obtain ⟨k, p, r, k0, e⟩ := norm_form G (φ := vd n) (vd_ne n0) fun v => by
    rw [vd_apply, val]; exact hn _
  have ev : ∀ v, n ⬝ᵥ v = k * T p r v := fun v => by rw [← vd_apply, e]; rfl
  have nn : ∀ v, 0 ≤ T p r (x4 K u z q g v) := fun v => nonneg_of_mul_nonneg_right (by rw [← ev]; exact hn v) k0
  refine ⟨k, p, r, k0, PT4.Fk.pg_sq inc hn3 fun t ht => ?_, PT4.Fk.pg_sq g17 (by norm_num) fun t ht => ?_, ev⟩
  · have := nn (.inl (t : ZMod (7 * m + 2)))
    rwa [x4_eq h, T_A, ZMod.val_natCast_of_lt ht] at this
  · have := nn (.inr (.inl (t : ZMod 17)))
    rwa [x4_eq h, T_B, ZMod.val_natCast_of_lt ht] at this

end PT4.Fm
