/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetAllDim.Def

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Step 6 of the Host Lemma: the segments.

E has dimension 5 + r, Psi : FF -> E is linear, and the forms F(sg,eps) are scaled such that F(sg,eps) o Psi = T(sg).
(a) The map (e,b) -> Psi e + sum b_i p_i is injective: at a cell of OK the form F(sg,0) kills all p_i, so T(sg) e = 0 for all sg in OK and e = 0; then F(sg,e_j) gives b_j = 0. So it is a bijection, and each vector is Psi e + sum b_i p_i.
(b) q_j = Psi h + sum a_i p_i. At OK: T(sg) h > 0 by the level 0, and T(sg) h + a_j F(sg,e_j)(p_j) = 0 by the level e_j; so a_j < 0. The last equation holds for all valid (sg,e_j).
(c) l = f + b s_j as in (C2), l* = Psi g + sum be_i p_i. The cells with f = 0: the level 0 gives T(sg) g = 0, so g = th f; the level e_i, i /= j, gives be_i = 0. The cells with f + b = 0 at the level e_j give T(sg) g + be_j F(p_j) = 0, and F(p_j) = - T(sg) h / a_j. So th f - (be_j / a_j) h = th' (f + b). If be_j = 0, then th = th' = 0 since 1, f are independent, and l* = 0, against (C1). So h is in <1,f>. The other cap gives h in <1,f'>, so h = x 1, x > 0.
(d) Then th = th' and - (be_j / a_j) x = th b, th /= 0. For i /= j take a cell with f + b = 0 and the level {i,j}: 0 = T(sg) (th f) + be_j F(p_j), T(sg) f = - b, so F(p_j) = - x / a_j; and 0 = F(q_j) = x + a_j F(p_j) + a_i F(p_i) = a_i F(p_i), F(p_i) > 0. So a_i = 0.
So q_j = x (Psi 1 - rh p_j) with rh = - a_j / x > 0.
(e) Phi (e,b) = Psi e + sum b_j rh_j p_j. At a valid (sg,eps) the form F kills rh_j p_j if eps_j = 0, and has the value T(sg) 1 = 1 there if eps_j = 1, because it kills q_j.

HOST LEMMA. Let C = C_T + C2, C2 a finite set in FF_r with
(C1) each w in C2 is positive at (sg,eps) for each cell sg of A x B outside the window and each corner eps;
(C2) for each j = 1..r there are two elements l = f + b s_j, l' = f' + b' s_j of C2, f, f' in FF, b, b' /= 0, 1, f, f' independent, such that for l (and in the same way for l'):  there are cells sg with f(sg) = 0 whose forms T(sg) have the common kernel R f in FF, and cells with f(sg) + b = 0 whose forms have the common kernel R(f+b), and all (sg,eps) with eps_j = 0 in the first case, eps_j = 1 in the second case, are in Q(C). Let a GG-system for the vectors LL be given such that GG contains all T(sg,eps), sg a cell of A x B, eps a corner, that are >= 0 on LL. Then there is a linear isomorphism Phi : FF_r -> E* with Phi(x) in R_{>0} x* for x = v_t, u_c, p_j, q_j and x in C_T, and F(sg,eps) o Phi in R_{>0} T(sg,eps) for all these (sg,eps). [For r = 0 this is (B3) and Step 5.]

Step 6 (segments). The p_j* are independent (Step 1), and N_0 = <p_1*, .., p_r*> meets V in 0: a vector of N_0 is killed by F(sg,0) for all sg in OK, and these forms span the dual of V. So E* = V + N_0. Write q_j* = Psi(h_j) + sum_i a_ji p_i*, h_j in FF. For sg in OK, F(sg,0) gives T(sg)(h_j) > 0. F(sg,e_j) kills q_j* and the p_i*, i /= j: T(sg)(h_j) + a_jj F(sg,e_j)(p_j*) = 0. So a_jj < 0. Scale p_j* by a positive factor: a_jj = -1. So F(sg,e_j)(p_j*) = T(sg)(h_j) for all (sg,e_j) in GG. (3.1) Let l = f + b s_j be as in (C2), l* = Psi(f*) + sum_i b_i* p_i*. The cells with f = 0, at the level 0, give T(sg)(f*) = 0; so f* = th f. The same cells at the level e_i, i /= j, give b_i* F(sg,e_i)(p_i*) = 0, so b_i* = 0. The cells with f + b = 0 at the level e_j give, by (3.1), T(sg)(th f + b_j* h_j) = 0; so th f + b_j* h_j = th' (f + b). If b_j* = 0, then th f = th' (f+b), and th = th' = 0, because f is not constant and b /= 0; so l* = 0, which is false. So h_j is in <1, f>. In the same way h_j is in <1, f'>. So h_j is a constant, and it is > 0. Scale p_j* and q_j* by the same factor: h_j = 1. Then th = th', b_j* = th b, and th /= 0. Let i /= j. Take a cell sg with f(sg) + b = 0 and the level e_i + e_j; F = F(sg,e_i+e_j). It kills l*: - th b + th b F(p_j*) = 0, so F(p_j*) = 1. It kills q_j* and p_m*, m not in {i,j}: 1 - 1 + a_ji F(p_i*) = 0, and F(p_i*) > 0. So a_ji = 0. So q_j* = Psi(1) - p_j*. Put Phi = Psi on FF, Phi(s_j) = p_j*. It is an isomorphism, Phi(p_j) = p_j*, Phi(q_j) = q_j*. For (sg,eps) in GG the form F(sg,eps) o Phi is T(sg) on FF; at s_j it is 0 if eps_j = 0, and it is 1 if eps_j = 1, because it kills q_j. So it is T(sg,eps).

Notes on the statements. `Seg` lists what the earlier steps give. No smallness, no realization near another one. The case r = 0 is included (the index set is empty).

=== STATEMENTS
* Seg, main : Words (the polar side). r = d - 4 >= 0. FF = R^5 = the affine functions e0 + e1 x + e2 X + e3 z + e4 Z; FF r = FF x R^r, the last r numbers are the coefficients of s_1, .., s_r. The form ev y on FF r is the value at the point y = (x,X,z,Z;s). KK_r is the set X >= x^2, Z >= z^2, 0 <= s_j <= 1. A cell (x,z) at the corner S is the point (x,x^2,z,z^2;1_S). A cap is an element of FF r. A base (`Base`) is a system of two polygons (side functions v_i, u_i), finitely many caps of FF, and a form B.A t c for each cell (t,c); some cells are in OK. `Seg` lists the state after the base is fixed: E has dimension 5 + r, Psi : FF -> E is linear, the forms F(t,c,S) of the valid cells satisfy F(t,c,S) o Psi = B.A t c, and the vectors P_j, Q_j, M_i of the elements s_j, 1 - s_j, L_i have the right signs and zeros.
* link : (c) for one linking cap: h is in <1,f>, and the coefficients of the cap
* qval : (b), (c), (d): q_j is a positive multiple of Psi 1 - rh p_j
-/

/-! # Facet all dim: seg

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Dim

section

variable {n m r : ℕ} {κ Λ : Type} {B : Base n m κ} {L : Λ → FF r} {E : Type} [AddCommGroup E] [Module ℝ E]

/-- the state after Step 5 -/
structure Seg (B : Base n m κ) (L : Λ → FF r) (Ψ : F5 →ₗ[ℝ] E) (P Q : Fin r → E) (M : Λ → E) (F : ZMod n → ZMod m → Finset (Fin r) → Dual ℝ E) : Prop where
  dim : finrank ℝ E = 5 + r
  ev : ∀ t c, B.A t c one = 1
  /-- cells of OK are valid at all corners, and their forms span the dual of FF -/
  okv : ∀ t c, B.ok t c → ∀ S, B.valid L t c S
  sp : ∀ e, (∀ t c, B.ok t c → B.A t c e = 0) → e = 0
  F0 : ∀ t c S, B.valid L t c S → ∀ e, F t c S (Ψ e) = B.A t c e
  p : ∀ t c S, B.valid L t c S → ∀ j, 0 ≤ F t c S (P j) ∧ (F t c S (P j) = 0 ↔ j ∉ S)
  q : ∀ t c S, B.valid L t c S → ∀ j, 0 ≤ F t c S (Q j) ∧ (F t c S (Q j) = 0 ↔ j ∈ S)
  l : ∀ t c S, B.valid L t c S → ∀ i, 0 ≤ F t c S (M i) ∧ (F t c S (M i) = 0 ↔ TL (B.A t c) S (L i) = 0)

variable {Ψ : F5 →ₗ[ℝ] E} {P Q : Fin r → E} {M : Λ → E} {F : ZMod n → ZMod m → Finset (Fin r) → Dual ℝ E}

theorem not_all_mult (f : F5) (h : ∀ g : F5, ∃ k : ℝ, g = k • f) : False := by
  obtain ⟨a, ha⟩ := h (Pi.single 0 1)
  obtain ⟨b, hb⟩ := h (Pi.single 1 1)
  have a0 : (1 : ℝ) = a * f 0 := by simpa using congrFun ha 0
  have a1 : (0 : ℝ) = a * f 1 := by simpa using congrFun ha 1
  have b1 : (1 : ℝ) = b * f 1 := by simpa using congrFun hb 1
  have f1 : f 1 = 0 := by
    rcases mul_eq_zero.1 a1.symm with h | h
    · rw [h, zero_mul] at a0; exact absurd a0 one_ne_zero
    · exact h
  rw [f1, mul_zero] at b1
  exact one_ne_zero b1

theorem Seg.exok (h : Seg B L Ψ P Q M F) : ∃ t c, B.ok t c := by
  by_contra hno
  push Not at hno
  have := h.sp (Pi.single 0 1) fun t c o => absurd o (hno t c)
  have := congrFun this 0
  simp at this

/-- the coordinates (a) -/
noncomputable def coo (Ψ : F5 →ₗ[ℝ] E) (P : Fin r → E) : FF r →ₗ[ℝ] E := Ψ.coprod (Fintype.linearCombination ℝ P)

theorem coo_apply (e : F5) (b : Fin r → ℝ) : coo Ψ P (e, b) = Ψ e + ∑ i, b i • P i := by simp [coo, Fintype.linearCombination_apply]

theorem Seg.val (h : Seg B L Ψ P Q M F) {t : ZMod n} {c : ZMod m} {S : Finset (Fin r)} (o : B.valid L t c S) (e : F5) (b : Fin r → ℝ) :
    F t c S (Ψ e + ∑ i, b i • P i) = B.A t c e + ∑ i ∈ S, b i * F t c S (P i) := by
  rw [map_add, h.F0 t c S o, map_sum]
  congr 1
  simp only [map_smul, smul_eq_mul]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  rw [((h.p t c S o i).2).2 hi, mul_zero]

theorem Seg.inj (h : Seg B L Ψ P Q M F) : Function.Injective (coo Ψ P) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨e, b⟩ hz
  rw [coo_apply] at hz
  have e0 : e = 0 := h.sp e fun t c o => by
    have := h.val (h.okv t c o ∅) e b
    rw [hz, map_zero, Finset.sum_empty, add_zero] at this
    exact this.symm
  obtain ⟨t, c, o⟩ := h.exok
  refine Prod.ext e0 (funext fun j => ?_)
  have h1 := h.val (h.okv t c o {j}) e b
  rw [hz, map_zero, Finset.sum_singleton, e0, map_zero, zero_add] at h1
  have h2 := h.p t c {j} (h.okv t c o {j}) j
  exact (mul_eq_zero.1 h1.symm).resolve_right fun q => (h2.2.1 q) (Finset.mem_singleton_self j)

theorem Seg.surj [FiniteDimensional ℝ E] (h : Seg B L Ψ P Q M F) (y : E) : ∃ (e : F5) (b : Fin r → ℝ), y = Ψ e + ∑ i, b i • P i := by
  have hs : Function.Surjective (coo Ψ P) := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [finrank_FF, h.dim])).1 h.inj
  obtain ⟨⟨e, b⟩, q⟩ := hs y
  exact ⟨e, b, by rw [← q, coo_apply]⟩

theorem lin_two {f : F5} {x y : ℝ} (h : LinearIndependent ℝ ![one, f]) (e : x • one + y • f = 0) : x = 0 ∧ y = 0 := by
  rw [Fintype.linearIndependent_iff] at h
  have := h ![x, y] (by rw [Fin.sum_univ_two]; exact e)
  exact ⟨this 0, this 1⟩

/-- (c) for one linking cap: h is in <1,f>, and the coefficients of the cap -/
theorem Seg.link [FiniteDimensional ℝ E] (h : Seg B L Ψ P Q M F) (c1 : B.C1 L) {j : Fin r} {i : Λ} {f : F5} {b : ℝ} (hL : L i = (f, b • Pi.single j 1)) (hb : b ≠ 0)
    (hf : LinearIndependent ℝ ![one, f]) (hk : B.Known L j f b) {g0 : F5} {a : Fin r → ℝ} (hQ : Q j = Ψ g0 + ∑ i, a i • P i) (aj : a j < 0) :
    ∃ x y th be : ℝ, g0 = x • one + y • f ∧ th ≠ 0 ∧ M i = th • Ψ f + be • P j ∧ (y = 0 → -(be / a j) * x = th * b) := by
  obtain ⟨g, be, hM⟩ := h.surj (M i)
  -- the values of the cap
  have tl0 : ∀ t c S, j ∉ S → TL (B.A t c) S (L i) = B.A t c f := fun t c S hS => by
    rw [hL, TL_apply]
    have : ∑ i ∈ S, (b • (Pi.single j 1 : Fin r → ℝ)) i = 0 := Finset.sum_eq_zero fun i hi => by
      have : i ≠ j := fun e => hS (e ▸ hi)
      simp [this]
    simp only [this, add_zero]
  have tl1 : ∀ t c S, j ∈ S → TL (B.A t c) S (L i) = B.A t c (f + b • one) := fun t c S hS => by
    rw [hL, TL_apply]
    have : ∑ i ∈ S, (b • (Pi.single j 1 : Fin r → ℝ)) i = b := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [hi]
      · intro q; exact absurd hS q
    simp only [this, map_add, map_smul, h.ev, smul_eq_mul, mul_one]
  -- the level 0
  obtain ⟨th, hth⟩ := hk.1 g fun t c z hv => by
    have o := hv ∅ (Finset.notMem_empty j)
    have := ((h.l t c ∅ o i).2).2 (by rw [tl0 t c ∅ (Finset.notMem_empty j), z])
    rw [hM, h.val o, Finset.sum_empty, add_zero] at this
    exact this
  -- the levels e_i, i /= j
  have be0 : ∀ i', i' ≠ j → be i' = 0 := by
    intro i' hi'
    by_contra hne
    refine not_all_mult f fun g' => hk.1 g' fun t c z hv => ?_
    exfalso
    have hjS : j ∉ ({i'} : Finset (Fin r)) := fun q => hi' (Finset.mem_singleton.1 q).symm
    have o := hv {i'} hjS
    have := ((h.l t c {i'} o i).2).2 (by rw [tl0 t c _ hjS, z])
    rw [hM, h.val o, Finset.sum_singleton, hth, map_smul, z, smul_zero, zero_add] at this
    exact ((h.p t c {i'} o i').2.1 ((mul_eq_zero.1 this).resolve_left hne)) (Finset.mem_singleton_self _)
  have hM' : M i = Ψ g + be j • P j := by
    rw [hM, Finset.sum_eq_single j]
    · intro i' _ hi'; rw [be0 i' hi', zero_smul]
    · intro q; exact absurd (Finset.mem_univ j) q
  -- the level e_j
  obtain ⟨th', hth'⟩ := hk.2 (g - (be j / a j) • g0) fun t c z hv => by
    have hjS := Finset.mem_singleton_self j
    have o := hv {j} hjS
    have e1 := ((h.l t c {j} o i).2).2 (by rw [tl1 t c _ hjS, z])
    rw [hM, h.val o, Finset.sum_singleton] at e1
    have e2 := ((h.q t c {j} o j).2).2 hjS
    rw [hQ, h.val o, Finset.sum_singleton] at e2
    have e3 : F t c {j} (P j) = -(B.A t c g0 / a j) := by
      have := aj.ne
      field_simp
      linarith
    rw [e3] at e1
    rw [map_sub, map_smul, smul_eq_mul]
    linear_combination e1
  rw [hth] at hth'
  have bne : be j ≠ 0 := by
    intro q
    rw [q, zero_div, zero_smul, sub_zero] at hth'
    obtain ⟨z1, z2⟩ := lin_two hf (x := -(th' * b)) (y := th - th') (by linear_combination (norm := module) hth')
    have z3 : th' = 0 := (mul_eq_zero.1 (neg_eq_zero.1 z1)).resolve_right hb
    have z4 : th = 0 := by linarith
    obtain ⟨t, c, o⟩ := h.exok
    have := c1 t c o ∅ i
    have e1 := (h.l t c ∅ (h.okv t c o ∅) i).2.1 (by rw [hM', hth, z4, q]; simp)
    exact this.ne' e1
  have cne : be j / a j ≠ 0 := div_ne_zero bne aj.ne
  -- h is in <1,f>
  have hg0 : g0 = ((be j / a j)⁻¹ * (-(th' * b))) • one + ((be j / a j)⁻¹ * (th - th')) • f := by
    have : (be j / a j) • g0 = (-(th' * b)) • one + (th - th') • f := by linear_combination (norm := module) -hth'
    calc g0 = (be j / a j)⁻¹ • ((be j / a j) • g0) := by rw [smul_smul, inv_mul_cancel₀ cne, one_smul]
      _ = _ := by rw [this, smul_add, smul_smul, smul_smul]
  refine ⟨_, _, th, be j, hg0, ?_, by rw [hM', hth, map_smul], ?_⟩
  · -- th /= 0
    intro q
    obtain ⟨t, c, o⟩ := h.exok
    -- if th = 0 the cap is a multiple of p_j, which is zero at the level 0, against (C1)
    have o0 := h.okv t c o ∅
    have e1 := (h.l t c ∅ o0 i).2.1 (by
      rw [hM', hth, q, zero_smul, map_zero, zero_add, map_smul, ((h.p t c ∅ o0 j).2).2 (Finset.notMem_empty j), smul_zero])
    exact (c1 t c o ∅ i).ne' e1
  · intro y0
    have : th - th' = 0 := (mul_eq_zero.1 y0).resolve_left (inv_ne_zero cne)
    have e : th' = th := by linarith
    have aj0 := aj.ne
    rw [e]
    field_simp

/-- (b), (c), (d): q_j is a positive multiple of Psi 1 - rh p_j -/
theorem Seg.qval [FiniteDimensional ℝ E] (h : Seg B L Ψ P Q M F) (c1 : B.C1 L) (c2 : B.C2 L) (j : Fin r) :
    ∃ rh x : ℝ, 0 < rh ∧ 0 < x ∧ Q j = x • (Ψ one - rh • P j) := by
  obtain ⟨g0, a, hQ⟩ := h.surj (Q j)
  obtain ⟨t0, c0, o0⟩ := h.exok
  have hjS := Finset.mem_singleton_self j
  have g0pos : 0 < B.A t0 c0 g0 := by
    have o := h.okv t0 c0 o0 ∅
    have e1 := h.q t0 c0 ∅ o j
    have e2 := h.val o g0 a
    rw [← hQ, Finset.sum_empty, add_zero] at e2
    rw [← e2]
    exact lt_of_le_of_ne e1.1 fun q => absurd (e1.2.1 q.symm) (Finset.notMem_empty j)
  have aj : a j < 0 := by
    have o := h.okv t0 c0 o0 {j}
    have e2 := ((h.q t0 c0 {j} o j).2).2 hjS
    rw [hQ, h.val o, Finset.sum_singleton] at e2
    have e3 := h.p t0 c0 {j} o j
    have e4 : 0 < F t0 c0 {j} (P j) := lt_of_le_of_ne e3.1 fun q => (e3.2.1 q.symm) hjS
    by_contra hn
    have := mul_nonneg (not_lt.1 hn) e4.le
    linarith
  obtain ⟨i, i', f, f', b, b', hL, hL', hb, hb', hind, hk, hk'⟩ := c2 j
  have ind : ∀ x y z : ℝ, x • one + y • f + z • f' = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
    intro x y z e
    rw [Fintype.linearIndependent_iff] at hind
    have := hind ![x, y, z] (by rw [Fin.sum_univ_three]; exact e)
    exact ⟨this 0, this 1, this 2⟩
  have hf : LinearIndependent ℝ ![one, f] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    obtain ⟨a0, a1, _⟩ := ind (g 0) (g 1) 0 (by rw [zero_smul, add_zero]; exact hg)
    intro k; fin_cases k
    · exact a0
    · exact a1
  have hf' : LinearIndependent ℝ ![one, f'] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    obtain ⟨a0, _, a1⟩ := ind (g 0) 0 (g 1) (by rw [zero_smul, add_zero]; exact hg)
    intro k; fin_cases k
    · exact a0
    · exact a1
  obtain ⟨x, y, th, be, e1, th0, hM, e2⟩ := h.link c1 hL hb hf hk hQ aj
  obtain ⟨x', y', _, _, e1', _, _, _⟩ := h.link c1 hL' hb' hf' hk' hQ aj
  obtain ⟨_, y0, _⟩ := ind (x - x') y (-y') (by rw [e1] at e1'; linear_combination (norm := module) e1')
  have hx : g0 = x • one := by rw [e1, y0, zero_smul, add_zero]
  have xpos : 0 < x := by rw [hx, map_smul, h.ev, smul_eq_mul, mul_one] at g0pos; exact g0pos
  have hbe : -(be / a j) * x = th * b := e2 y0
  -- (d)
  have a0 : ∀ i', i' ≠ j → a i' = 0 := by
    intro i' hi'
    by_contra hne
    refine not_all_mult (f + b • one) fun g' => hk.2 g' fun t c z hv => ?_
    exfalso
    have m1 : j ∈ ({i', j} : Finset (Fin r)) := by simp
    have m2 : i' ∈ ({i', j} : Finset (Fin r)) := by simp
    have o := hv {i', j} m1
    have tl : TL (B.A t c) {i', j} (L i) = 0 := by
      rw [hL, TL_apply, Finset.sum_pair hi']
      rw [map_add, map_smul, h.ev, smul_eq_mul, mul_one] at z
      simpa [hi'] using z
    have u1 := ((h.l t c _ o i).2).2 tl
    rw [hM, map_add, map_smul, map_smul, h.F0 t c _ o, smul_eq_mul, smul_eq_mul] at u1
    have z' : B.A t c f = -b := by rw [map_add, map_smul, h.ev, smul_eq_mul, mul_one] at z; linarith
    rw [z'] at u1
    have u2 := ((h.q t c _ o j).2).2 m1
    rw [hQ, h.val o, Finset.sum_pair hi', hx, map_smul, h.ev, smul_eq_mul, mul_one] at u2
    have u3 : 0 < F t c {i', j} (P i') := lt_of_le_of_ne (h.p t c _ o i').1 fun q => ((h.p t c _ o i').2.1 q.symm) m2
    have bne : be ≠ 0 := by
      rintro rfl
      rw [zero_div, neg_zero, zero_mul] at hbe
      exact (mul_ne_zero th0 hb) hbe.symm
    have u4 : x + a j * F t c {i', j} (P j) = 0 := by
      have v1 : be * F t c {i', j} (P j) = th * b := by linarith
      rw [← hbe] at v1
      have v2 : F t c {i', j} (P j) = -(x / a j) := by
        apply mul_left_cancel₀ bne
        rw [v1]; ring
      rw [v2]
      have := aj.ne
      field_simp
      ring
    have u5 : a i' * F t c {i', j} (P i') = 0 := by linarith
    exact (mul_ne_zero hne u3.ne') u5
  refine ⟨-(a j) / x, x, div_pos (neg_pos.2 aj) xpos, xpos, ?_⟩
  rw [hQ, Finset.sum_eq_single j (fun i' _ hi' => by rw [a0 i' hi', zero_smul]) (fun q => absurd (Finset.mem_univ j) q), hx, map_smul, smul_sub, smul_smul]
  have : x * (-(a j) / x) = -(a j) := by field_simp
  rw [this]; module

/-- STEP 6 -/
theorem Seg.main [FiniteDimensional ℝ E] (h : Seg B L Ψ P Q M F) (c1 : B.C1 L) (c2 : B.C2 L) :
    ∃ Φ : FF r ≃ₗ[ℝ] E, (∀ e, Φ (e, 0) = Ψ e) ∧ (∀ j, ∃ k : ℝ, 0 < k ∧ Φ (pp j) = k • P j) ∧ (∀ j, ∃ k : ℝ, 0 < k ∧ Φ (qq j) = k • Q j) ∧
      ∀ t c S, B.valid L t c S → ∀ e, F t c S (Φ e) = TL (B.A t c) S e := by
  choose rh x rpos xpos hQ using h.qval c1 c2
  let Φ0 : FF r →ₗ[ℝ] E := coo Ψ fun j => rh j • P j
  have ap : ∀ e b, Φ0 (e, b) = Ψ e + ∑ i, (b i * rh i) • P i := fun e b => by
    rw [coo_apply]; simp only [smul_smul]
  have hi : Function.Injective Φ0 := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨e, b⟩ hz
    rw [ap, ← coo_apply (b := fun i => b i * rh i)] at hz
    have := h.inj (hz.trans (map_zero _).symm)
    refine Prod.ext (Prod.ext_iff.1 this).1 (funext fun j => ?_)
    exact (mul_eq_zero.1 (congrFun (Prod.ext_iff.1 this).2 j)).resolve_right (rpos j).ne'
  let Φ : FF r ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveOfFinrankEq Φ0 hi (by rw [finrank_FF, h.dim])
  have hΦ : ∀ e b, Φ (e, b) = Ψ e + ∑ i, (b i * rh i) • P i := ap
  have single : ∀ (j : Fin r) (s : ℝ), ∑ i, ((s • (Pi.single j 1 : Fin r → ℝ)) i * rh i) • P i = (s * rh j) • P j := fun j s => by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · intro q; exact absurd (Finset.mem_univ j) q
  refine ⟨Φ, fun e => by rw [hΦ]; simp, fun j => ⟨rh j, rpos j, ?_⟩, fun j => ⟨(x j)⁻¹, inv_pos.2 (xpos j), ?_⟩, ?_⟩
  · have := single j 1
    rw [one_smul, one_mul] at this
    rw [pp, hΦ, this, map_zero, zero_add]
  · have := single j (-1)
    rw [neg_one_smul, neg_one_mul] at this
    rw [qq, hΦ, this, hQ j, smul_smul, inv_mul_cancel₀ (xpos j).ne', one_smul]
    module
  · rintro t c S o ⟨e, b⟩
    rw [hΦ, h.val o, TL_apply]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have e1 := ((h.q t c S o j).2).2 hj
    rw [hQ j, map_smul, map_sub, h.F0 t c S o, h.ev, map_smul, smul_eq_mul, smul_eq_mul] at e1
    have e2 := (mul_eq_zero.1 e1).resolve_left (xpos j).ne'
    have e3 : rh j * F t c S (P j) = 1 := by linarith
    rw [mul_assoc, e3, mul_one]

end

end PT4.Dim
