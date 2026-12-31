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
Steps 1 to 3 of the Host Lemma (planes and their common line) in a space of any dimension 5 + r.

Step 1. At a cell of OK the forms F(0), F(e_1), .., F(e_r) have together a kernel of dimension at most 4: the map x -> (F(0) x, F(e_j) x) is onto, because p_j is killed by all of them but F(e_j), and v_(t+1) is not killed by F(0). The sides v_(i-1), v_i, u_(r-1), u_r lie in this kernel K(i,r); if (i,r), (i+1,r) are in OK they are independent (`ind5`), so they are a basis of it; a vector of K(i,r) that the form at (i+1,r) kills has the coefficient 0 at v_(i-1). This is `Cmb` for the caps. Step 2. As in the text, with `Cmb`.
Step 3. Let VV, UU be the spans, and suppose that they meet in 0 only. Let W be a domino cap in the row j at the column i, with the further rim cell (t,j). W = a v_i + g = a' v_i + g' with g in <u_j,u_(j+1)>, g' in <u_(j-2),u_(j-1)>. So a = a', g = g'. At (t,j) the sides v_(t-1), v_t, u_(j-1), u_j are independent, so a basis of K(t,j), which contains W. So a v_i is in <v_(t-1),v_t> and the form at (t,j) gives a = 0; g is in <u_(j-1),u_j>, in <u_j,u_(j+1)> and in <u_(j-2),u_(j-1)>; three neighbours are independent, so g = 0 and W = 0. But some form is positive at W.
Step 4, first half. Let o /= 0 be in VV and in UU. The sign of F(t,c)(o) depends only on t and only on c, so by the connectedness it is constant, and it is not 0.

Step 1 (four-dimensional kernels). Let sg = (t,c) be in OK. Let Z(sg) be the common kernel of the F(sg,eps), all corners eps. Then dim Z(sg) <= 4. The forms F(sg,0), F(sg,e_1), .., F(sg,e_r) are independent: p_j* is killed by F(sg,0) and by F(sg,e_i), i /= j, not by F(sg,e_j); so in a relation the coefficients of the F(sg,e_j) are 0, and F(sg,0) /= 0. So dim Z(sg) <= (5+r) - (r+1) = 4. Z(sg) contains v_(t-1), v_t, u_(c-1), u_c and the c in C_T with sg in the rim.
(1a) u_(c-1), u_c, u_(c+1) are independent: a form of the row c kills the first two and not the third, a form of the row c+1 kills the last two and not the first, u_c /= 0. The same for the v. (1b) v_i, u_(c-1), u_c are independent: the row c has an OK cell in a column that is not i or i+1. (1c) If (i,c), (i+1,c) are in OK, then v_(i-1), v_i, v_(i+1), u_(c-1), u_c are independent: F((i,c),0) kills all but v_(i+1), F((i+1,c),0) all but v_(i-1); then (1b). So v_(i-1), v_i, u_(c-1), u_c is a basis of Z(i,c), and a vector in Z(i,c) and Z(i+1,c) is in <v_i, u_(c-1), u_c> [F((i+1,c),0) kills it and does not kill v_(i-1)]. Step 2 (planes). Let w be the vector of a domino cap in the row j at the column i. By (1c) for the rows j+1 and j-1: w = a v_i + g = a' v_i + g', g in <u_j, u_(j+1)>, g' in <u_(j-2), u_(j-1)>. CLAIM: if the row j has three dominoes as in (B2), then u_(j-2), u_(j-1), u_j, u_(j+1) are dependent. Suppose not. If a = a', then g = g' = 0, w = a v_i; the form at (t*,j) kills w and not v_i, so w = 0, which is false. So v_i is in the span of the four u. For the three columns i_1, i_2, i_3 put F_l = F((i_l,j-1),0). It kills u_(j-2), u_(j-1), v_(i_l), and x_l = F_l(u_j), y_l = F_l(u_(j+1)), F_l(v_(i_m)), m /= l, are > 0. Let a_l, b_l be the coordinates of v_(i_l) at u_j, u_(j+1). Then a_l x_l + b_l y_l = 0 and a_m x_l + b_m y_l > 0, so b_m (y_l/x_l - y_m/x_m) > 0 for m /= l. So b_l and b_m have opposite signs for each pair of three numbers, which is impossible. With at most three consecutive exceptions, all u_c lie in a space UU of dimension 3; in the same way all v_t lie in VV of dimension 3. Step 3 (dim(VV + UU) = 5). By (1c) it is >= 5. Suppose VV and UU meet in 0. Take a domino w as above. Then a = a' and g = g' by uniqueness. The vectors v_(t*-1), v_(t*), u_(j-1), u_j are independent, so they are a basis of Z(t*,j), which contains w. So a v_i is in <v_(t*-1), v_(t*)>. The form at (t*,j) kills these two and not v_i, so a = 0, and g is in <u_(j-1), u_j>, in <u_j, u_(j+1)> and in <u_(j-2), u_(j-1)>. The first two meet in <u_j> and u_j is not in the third (1a). So w = 0, which is false. So VV and UU meet in a line R o*, and V := VV + UU has dimension 5.

Notes on the statements. V, U, W are the vectors of ONE arbitrary system, `rim` and `ok` the table; no realization is near another one here. `K t r` is any family of subspaces with the two stated properties, so the levels do not occur in this file.

=== STATEMENTS
* Cmb, Ker, planes, line, cap_mem : Words. E is a real vector space; V_i (i in Z/n), U_j (j in Z/m), W_k are vectors of E, F(t,c) are linear forms on E; the table `Side` gives their signs and zeros at the cells of OK (V_i is 0 at the columns i, i+1; U_j at the rows j, j+1; W_k at its rim cells).
* capV : If U(j-2), .., U(j+1) are independent and there is a domino cap in row j at column i, then V i is in their span
* dep : The claim of Step 2: this is the place where the three domino caps are used
-/

/-! # Facet all dim: planes

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Dim

open PT4.Red (Side Dom Three Apart Conn nz nz1 nz2 nz3 two three v0 u0 vp up w0 Wne ind3 ind5 val in_three colval sgn vzero)

section

variable {n m : ℕ} {E κ : Type} [AddCommGroup E] [Module ℝ E] {V : ZMod n → E} {U : ZMod m → E} {W : κ → E} {F : ZMod n → ZMod m → Dual ℝ E}
  {ok : ZMod n → ZMod m → Prop} {rim : κ → ZMod n → ZMod m → Prop}

/-- a cap with the rim cells (i,r), (i+1,r) is a combination of V i, U (r-1), U r -/
def Cmb (V : ZMod n → E) (U : ZMod m → E) (W : κ → E) (ok : ZMod n → ZMod m → Prop) (rim : κ → ZMod n → ZMod m → Prop) : Prop :=
  ∀ i r k, ok i r → ok (i + 1) r → rim k i r → rim k (i + 1) r → ∃ a b c : ℝ, W k = a • V i + b • U (r - 1) + c • U r

/-! ## 1. Four independent vectors in a space of dimension at most 4 -/
theorem four_gen [FiniteDimensional ℝ E] {K : Submodule ℝ E} (hK : finrank ℝ K ≤ 4) {a b c d : E} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K)
    (hi : ∀ x y z w : ℝ, x • a + y • b + z • c + w • d = 0 → x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0) {e : E} (he : e ∈ K) :
    ∃ x y z w : ℝ, e = x • a + y • b + z • c + w • d := by
  have li : LinearIndependent ℝ ![a, b, c, d] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_four] at hg
    obtain ⟨a0, a1, a2, a3⟩ := hi _ _ _ _ hg
    intro k
    fin_cases k
    · exact a0
    · exact a1
    · exact a2
    · exact a3
  have le : Submodule.span ℝ (Set.range ![a, b, c, d]) ≤ K := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have r1 : finrank ℝ (Submodule.span ℝ (Set.range ![a, b, c, d])) = 4 := by rw [finrank_span_eq_card li, Fintype.card_fin]
  have eq := Submodule.eq_of_le_of_finrank_le le (by rw [r1]; exact hK)
  rw [← eq] at he
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 he
  rw [Fin.sum_univ_four] at hg
  exact ⟨g 0, g 1, g 2, g 3, hg.symm⟩

/-- the kernels of the cells: K t r has dimension at most 4 and contains the sides and the caps that vanish at (t,r); the form F t r kills it -/
structure Ker (V : ZMod n → E) (U : ZMod m → E) (W : κ → E) (F : ZMod n → ZMod m → Dual ℝ E) (ok : ZMod n → ZMod m → Prop)
    (rim : κ → ZMod n → ZMod m → Prop) (K : ZMod n → ZMod m → Submodule ℝ E) : Prop where
  dim : ∀ t r, ok t r → finrank ℝ (K t r) ≤ 4
  v1 : ∀ t r, ok t r → V (t - 1) ∈ K t r
  v2 : ∀ t r, ok t r → V t ∈ K t r
  u1 : ∀ t r, ok t r → U (r - 1) ∈ K t r
  u2 : ∀ t r, ok t r → U r ∈ K t r
  w : ∀ t r k, ok t r → rim k t r → W k ∈ K t r

/-- (1c) -/
theorem cmb_of_ker [FiniteDimensional ℝ E] {K : ZMod n → ZMod m → Submodule ℝ E} (hn : 4 ≤ n) (hm : 4 ≤ m) (h : Side V U W F ok rim) (hK : Ker V U W F ok rim K) :
    Cmb V U W ok rim := by
  intro i r k o1 o2 r1 r2
  have n1 := nz1 hn
  have n2 := nz2 hn
  obtain ⟨x, y, z, w, q⟩ := four_gen (hK.dim i r o1) (hK.v1 i r o1) (hK.v2 i r o1) (hK.u1 i r o1) (hK.u2 i r o1) (fun x y z w e => by
    obtain ⟨a1, a2, _, a4, a5⟩ := ind5 hn hm h i r o1 o2 (a := x) (b := y) (c := 0) (d := z) (e := w) (by rw [zero_smul, add_zero]; exact e)
    exact ⟨a1, a2, a4, a5⟩) (hK.w i r k o1 r1)
  have e1 := congrArg (F (i + 1) r) q
  simp only [map_add, map_smul, smul_eq_mul] at e1
  rw [w0 h o2 r2, v0 h o2 (i := i) (.inr rfl), u0 h o2 (j := r - 1) (.inr (by ring)), u0 h o2 (j := r) (.inl rfl)] at e1
  have p1 := vp h o2 (i := i - 1) (fun x => n2 (by linear_combination x)) (fun x => n1 (by linear_combination x))
  have hx : x = 0 := (mul_eq_zero.1 (by linarith : x * F (i + 1) r (V (i - 1)) = 0)).resolve_right p1.ne'
  exact ⟨y, z, w, by rw [q, hx, zero_smul, zero_add]⟩

/-! ## 2. Step 2 (the text, with `Cmb`) -/
/-- if U(j-2), .., U(j+1) are independent and there is a domino cap in row j at column i, then V i is in their span -/
theorem capV (_ : 4 ≤ n) (_ : 4 ≤ m) (hC : Cmb V U W ok rim) (h : Side V U W F ok rim) (j : ZMod m)
    (H : ∀ a b c d : ℝ, a • U (j - 2) + b • U (j - 1) + c • U j + d • U (j + 1) = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) (i : ZMod n) (c : κ) (D : Dom ok rim c i j) :
    ∃ x y z u : ℝ, V i = x • U (j - 2) + y • U (j - 1) + z • U j + u • U (j + 1) := by
  obtain ⟨⟨o1, o2, o3, o4⟩, ⟨r1, r2, r3, r4⟩, t, ot, rt, t1, t2⟩ := D
  obtain ⟨a, b, e, q⟩ := hC i (j + 1) c o3 o4 r3 r4
  obtain ⟨a', b', e', q'⟩ := hC i (j - 1) c o1 o2 r1 r2
  rw [show j + 1 - 1 = j by ring] at q
  rw [show j - 1 - 1 = j - 2 by ring] at q'
  by_cases haa : a = a'
  · exfalso
    have z : (-b') • U (j - 2) + (-e') • U (j - 1) + b • U j + e • U (j + 1) = 0 := by
      have : a • V i + b • U j + e • U (j + 1) = a • V i + b' • U (j - 2) + e' • U (j - 1) := by rw [← q, q', haa]
      linear_combination (norm := module) this
    obtain ⟨_, _, hb, he⟩ := H _ _ _ _ z
    have q2 : W c = a • V i := by rw [q, hb, he]; simp
    have w1 := w0 h ot rt
    rw [q2, map_smul, smul_eq_mul] at w1
    have ha : a = 0 := (mul_eq_zero.1 w1).resolve_right (vp h ot t1 t2).ne'
    exact Wne h c (by rw [q2, ha, zero_smul])
  · have hne : a - a' ≠ 0 := sub_ne_zero.2 haa
    have z : (a - a') • V i = b' • U (j - 2) + e' • U (j - 1) + (-b) • U j + (-e) • U (j + 1) := by
      have : a • V i + b • U j + e • U (j + 1) = a' • V i + b' • U (j - 2) + e' • U (j - 1) := by rw [← q, q']
      linear_combination (norm := module) this
    refine ⟨(a - a')⁻¹ * b', (a - a')⁻¹ * e', (a - a')⁻¹ * (-b), (a - a')⁻¹ * (-e), ?_⟩
    calc V i = (a - a')⁻¹ • ((a - a') • V i) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = _ := by rw [z]; simp only [smul_add, smul_smul]

/-- the claim of Step 2: this is the place where the three domino caps are used -/
theorem dep (hn : 4 ≤ n) (hm : 4 ≤ m) (hC : Cmb V U W ok rim) (h : Side V U W F ok rim) (j : ZMod m) (D : Three ok rim j) :
    ¬ ∀ a b c d : ℝ, a • U (j - 2) + b • U (j - 1) + c • U j + d • U (j + 1) = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  intro H
  obtain ⟨c₁, c₂, c₃, i₁, i₂, i₃, D1, D2, D3, f12, f13, f23⟩ := D
  have pair : ∀ i i' (_ : Apart i i') (_ : ok i (j - 1)) (_ : ok i' (j - 1)), ∀ a b c d a' b' c' d' : ℝ,
      V i = a • U (j - 2) + b • U (j - 1) + c • U j + d • U (j + 1) →
      V i' = a' • U (j - 2) + b' • U (j - 1) + c' • U j + d' • U (j + 1) → d * d' < 0 := by
    intro i i' f o o' a b c d a' b' c' d' q q'
    obtain ⟨f1, f2, f4⟩ := f
    obtain ⟨z1, z2, p1, _⟩ := val hm h j i o
    obtain ⟨z1', z2', p1', _⟩ := val hm h j i' o'
    have e1 := v0 h o (i := i) (.inl rfl)
    have e2 := v0 h o' (i := i') (.inl rfl)
    have g1 := vp h o (i := i') f1 f2
    have g2 := vp h o' (i := i) (fun x => f1 x.symm) f4
    rw [q] at e1 g2
    rw [q'] at e2 g1
    simp only [map_add, map_smul, smul_eq_mul, z1, z2, z1', z2', mul_zero, zero_add] at e1 e2 g1 g2
    exact two p1 p1' e1 e2 g1 g2
  obtain ⟨_, _, _, _, q1⟩ := capV hn hm hC h j H i₁ c₁ D1
  obtain ⟨_, _, _, _, q2⟩ := capV hn hm hC h j H i₂ c₂ D2
  obtain ⟨_, _, _, _, q3⟩ := capV hn hm hC h j H i₃ c₃ D3
  exact three (pair _ _ f12 D1.1.1 D2.1.1 _ _ _ _ _ _ _ _ q1 q2) (pair _ _ f13 D1.1.1 D3.1.1 _ _ _ _ _ _ _ _ q1 q3) (pair _ _ f23 D2.1.1 D3.1.1 _ _ _ _ _ _ _ _ q2 q3)

theorem next (hn : 4 ≤ n) (hm : 4 ≤ m) (hC : Cmb V U W ok rim) (h : Side V U W F ok rim) (j : ZMod m) (D : Three ok rim j) :
    ∃ a b c : ℝ, U (j + 1) = a • U (j - 2) + b • U (j - 1) + c • U j := by
  have H := dep hn hm hC h j D
  push Not at H
  obtain ⟨a, b, c, d, e, hne⟩ := H
  have hd0 : d ≠ 0 := by
    intro hd0
    have q : a • U (j - 1 - 1) + b • U (j - 1) + c • U (j - 1 + 1) = 0 := by
      rw [show j - 1 - 1 = j - 2 by ring, show j - 1 + 1 = j by ring]
      rw [hd0, zero_smul, add_zero] at e
      exact e
    obtain ⟨ha, hb, hc⟩ := ind3 hm h (j - 1) q
    exact hne ha hb hc hd0
  refine ⟨-(d⁻¹ * a), -(d⁻¹ * b), -(d⁻¹ * c), ?_⟩
  have e' : d • U (j + 1) = -(a • U (j - 2) + b • U (j - 1) + c • U j) := by linear_combination (norm := module) e
  calc U (j + 1) = d⁻¹ • (d • U (j + 1)) := by rw [smul_smul, inv_mul_cancel₀ hd0, one_smul]
    _ = _ := by rw [e']; simp only [smul_neg, smul_add, smul_smul, neg_smul, neg_add]

/-! ## 4. Step 3: the planes -/
theorem planes [NeZero m] [FiniteDimensional ℝ E] (hn : 4 ≤ n) (hm : 4 ≤ m) (hC : Cmb V U W ok rim) (h : Side V U W F ok rim) (j k : ZMod m) :
    ∃ a b c : ℝ, U k = a • U (j - 1) + b • U j + c • U (j + 1) := by
  obtain ⟨j₀, hj⟩ := h.dom
  let S := Submodule.span ℝ ({U (j₀ + 1), U (j₀ + 2), U (j₀ + 3)} : Set E)
  have key : ∀ u : ℕ, u + 3 ≤ m → U (j₀ + 1 + u) ∈ S ∧ U (j₀ + 2 + u) ∈ S ∧ U (j₀ + 3 + u) ∈ S := by
    intro u
    induction u with
    | zero =>
      intro _
      simp only [Nat.cast_zero, add_zero]
      exact ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩
    | succ u ih =>
      intro hu
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have e1 : j₀ + 1 + ((u + 1 : ℕ) : ZMod m) = j₀ + 2 + u := by push_cast; ring
      have e2 : j₀ + 2 + ((u + 1 : ℕ) : ZMod m) = j₀ + 3 + u := by push_cast; ring
      have e3 : j₀ + 3 + ((u + 1 : ℕ) : ZMod m) = j₀ + 3 + u + 1 := by push_cast; ring
      rw [e1, e2, e3]
      refine ⟨h2, h3, ?_⟩
      have k3 : ((u + 3 : ℕ) : ZMod m) ≠ 0 := nz _ (by omega) (by omega)
      have k2 : ((u + 2 : ℕ) : ZMod m) ≠ 0 := nz _ (by omega) (by omega)
      have k1 : ((u + 1 : ℕ) : ZMod m) ≠ 0 := nz _ (by omega) (by omega)
      push_cast at k1 k2 k3
      obtain ⟨a, b, c, q⟩ := next hn hm hC h (j₀ + 3 + u) (hj _ (fun x => k3 (by linear_combination x)) (fun x => k2 (by linear_combination x)) (fun x => k1 (by linear_combination x)))
      rw [show j₀ + 3 + (u : ZMod m) - 2 = j₀ + 1 + u by ring, show j₀ + 3 + (u : ZMod m) - 1 = j₀ + 2 + u by ring] at q
      rw [q]
      exact S.add_mem (S.add_mem (S.smul_mem _ h1) (S.smul_mem _ h2)) (S.smul_mem _ h3)
  have all : ∀ k, U k ∈ S := by
    intro k
    obtain ⟨w, hw, hk⟩ : ∃ w : ℕ, w < m ∧ k = j₀ + 1 + w := ⟨(k - j₀ - 1).val, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val]; ring⟩
    obtain ⟨_, l2, l3⟩ := key (m - 3) (by omega)
    rcases Nat.lt_or_ge w (m - 2) with c | c
    · rw [hk]; exact (key w (by omega)).1
    rcases Nat.lt_or_ge w (m - 1) with c' | c'
    · have : ((w : ℕ) : ZMod m) = 1 + ((m - 3 : ℕ) : ZMod m) := by
        rw [show w = 1 + (m - 3) by omega]; push_cast; ring
      rw [hk, this]
      convert l2 using 2; ring
    · have : ((w : ℕ) : ZMod m) = 2 + ((m - 3 : ℕ) : ZMod m) := by
        rw [show w = 2 + (m - 3) by omega]; push_cast; ring
      rw [hk, this]
      convert l3 using 2; ring
  -- S has dimension at most 3, so three independent vectors of S span it
  have li : LinearIndependent ℝ ![U (j - 1), U j, U (j + 1)] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    obtain ⟨a0, a1, a2⟩ := ind3 hm h j hg
    intro k
    fin_cases k
    · exact a0
    · exact a1
    · exact a2
  have le : Submodule.span ℝ (Set.range ![U (j - 1), U j, U (j + 1)]) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact all _
    · exact all _
    · exact all _
  have r1 : finrank ℝ (Submodule.span ℝ (Set.range ![U (j - 1), U j, U (j + 1)])) = 3 := by rw [finrank_span_eq_card li, Fintype.card_fin]
  have r2 : finrank ℝ S ≤ 3 := by
    classical
    have := finrank_span_finset_le_card (R := ℝ) (({U (j₀ + 1), U (j₀ + 2), U (j₀ + 3)} : Finset E))
    have c3 : (({U (j₀ + 1), U (j₀ + 2), U (j₀ + 3)} : Finset E)).card ≤ 3 := Finset.card_le_three
    simp only [Finset.coe_insert, Finset.coe_singleton] at this
    exact this.trans c3
  have eq := Submodule.eq_of_le_of_finrank_le le (by rw [r1]; exact r2)
  have hk : U k ∈ Submodule.span ℝ (Set.range ![U (j - 1), U j, U (j + 1)]) := by rw [eq]; exact all k
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hk
  rw [Fin.sum_univ_three] at hg
  exact ⟨g 0, g 1, g 2, hg.symm⟩

/-! ## 3. Step 3: the two planes meet -/
theorem Une (hm : 4 ≤ m) (h : Side V U W F ok rim) (j : ZMod m) : U j ≠ 0 := fun e => by
  have := (ind3 hm h j (a := 0) (b := 1) (c := 0) (by rw [e]; simp)).2.1
  exact one_ne_zero this

theorem meet [NeZero n] [NeZero m] [FiniteDimensional ℝ E] {K : ZMod n → ZMod m → Submodule ℝ E} (hn : 4 ≤ n) (hm : 4 ≤ m) (h : Side V U W F ok rim)
    (h' : Side U V W (fun r t => F t r) (fun r t => ok t r) (fun c r t => rim c t r)) (hK : Ker V U W F ok rim K) :
    ∃ o : E, o ∈ Submodule.span ℝ (Set.range V) ∧ o ∈ Submodule.span ℝ (Set.range U) ∧ o ≠ 0 := by
  by_contra hno
  push Not at hno
  have hC := cmb_of_ker hn hm h hK
  have mV : ∀ i, V i ∈ Submodule.span ℝ (Set.range V) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have mU : ∀ i, U i ∈ Submodule.span ℝ (Set.range U) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have n1 := nz1 hm
  have n2 := nz2 hm
  have n3 := nz3 hm
  obtain ⟨j₀, hj⟩ := h.dom
  obtain ⟨k, _, _, i, _, _, D, _⟩ := hj (j₀ + 3) (fun x => n3 (by linear_combination x)) (fun x => n2 (by linear_combination x)) (fun x => n1 (by linear_combination x))
  generalize j₀ + 3 = j at D
  obtain ⟨⟨o1, o2, o3, o4⟩, ⟨r1, r2, r3, r4⟩, t, ot, rt, t1, t2⟩ := D
  obtain ⟨a, b, e, q⟩ := hC i (j + 1) k o3 o4 r3 r4
  obtain ⟨a', b', e', q'⟩ := hC i (j - 1) k o1 o2 r1 r2
  rw [show j + 1 - 1 = j by ring] at q
  rw [show j - 1 - 1 = j - 2 by ring] at q'
  have hVi : V i ≠ 0 := Une hn h' i
  -- a = a'
  have haa : a = a' := by
    have e1 : (a - a') • V i = b' • U (j - 2) + e' • U (j - 1) - (b • U j + e • U (j + 1)) := by
      have : a • V i + b • U j + e • U (j + 1) = a' • V i + b' • U (j - 2) + e' • U (j - 1) := by rw [← q, q']
      linear_combination (norm := module) this
    have e2 := hno _ (Submodule.smul_mem _ (a - a') (mV i)) (by
      rw [e1]
      exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (mU _)) (Submodule.smul_mem _ _ (mU _)))
        (Submodule.add_mem _ (Submodule.smul_mem _ _ (mU _)) (Submodule.smul_mem _ _ (mU _))))
    exact sub_eq_zero.1 ((smul_eq_zero.1 e2).resolve_right hVi)
  have g1 : b • U j + e • U (j + 1) = b' • U (j - 2) + e' • U (j - 1) := by
    have : a • V i + b • U j + e • U (j + 1) = a • V i + b' • U (j - 2) + e' • U (j - 1) := by rw [← q, q', haa]
    linear_combination (norm := module) this
  -- the cell (t,j)
  obtain ⟨x, y, z, w, p⟩ := four_gen (hK.dim t j ot) (hK.v1 t j ot) (hK.v2 t j ot) (hK.u1 t j ot) (hK.u2 t j ot) (fun x y z w e0 => by
    have e1 : x • V (t - 1) + y • V t = -(z • U (j - 1) + w • U j) := by linear_combination (norm := module) e0
    have e2 := hno _ (Submodule.add_mem _ (Submodule.smul_mem _ x (mV (t - 1))) (Submodule.smul_mem _ y (mV t))) (by
      rw [e1]
      exact Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (mU _)) (Submodule.smul_mem _ _ (mU _))))
    obtain ⟨x0, y0, _⟩ := ind3 hn h' t (a := x) (b := y) (c := 0) (by rw [zero_smul, add_zero]; exact e2)
    rw [e2] at e1
    obtain ⟨z0, w0, _⟩ := ind3 hm h j (a := z) (b := w) (c := 0) (by rw [zero_smul, add_zero]; exact neg_eq_zero.1 e1.symm)
    exact ⟨x0, y0, z0, w0⟩) (hK.w t j k ot rt)
  have s1 : a • V i - (x • V (t - 1) + y • V t) = z • U (j - 1) + w • U j - (b • U j + e • U (j + 1)) := by
    have : a • V i + b • U j + e • U (j + 1) = x • V (t - 1) + y • V t + z • U (j - 1) + w • U j := by rw [← q, p]
    linear_combination (norm := module) this
  have s2 := hno _ (Submodule.sub_mem _ (Submodule.smul_mem _ a (mV i)) (Submodule.add_mem _ (Submodule.smul_mem _ x (mV (t - 1))) (Submodule.smul_mem _ y (mV t)))) (by
    rw [s1]
    exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (mU _)) (Submodule.smul_mem _ _ (mU _)))
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (mU _)) (Submodule.smul_mem _ _ (mU _))))
  have a0 : a = 0 := by
    have e1 := congrArg (F t j) s2
    simp only [map_sub, map_add, map_smul, smul_eq_mul, map_zero] at e1
    rw [v0 h ot (i := t - 1) (.inr (by ring)), v0 h ot (i := t) (.inl rfl)] at e1
    exact (mul_eq_zero.1 (by linarith : a * F t j (V i) = 0)).resolve_right (vp h ot t1 t2).ne'
  rw [s2] at s1
  obtain ⟨_, _, e0⟩ := ind3 hm h j (a := z) (b := w - b) (c := -e) (by rw [s1]; module)
  have e0' : e = 0 := by linarith
  obtain ⟨_, _, b0⟩ := ind3 hm h (j - 1) (a := b') (b := e') (c := -b) (by
    rw [show j - 1 - 1 = j - 2 by ring, show j - 1 + 1 = j by ring]
    rw [e0', zero_smul, add_zero] at g1
    rw [neg_smul, g1]; module)
  have b0' : b = 0 := by linarith
  exact Wne h k (by rw [q, a0, b0', e0']; simp)

/-! ## 4. The space VV + UU has dimension 5; the sign at the common line -/
theorem span_three [NeZero n] (pV : ∀ i k : ZMod n, ∃ a b c : ℝ, V k = a • V (i - 1) + b • V i + c • V (i + 1)) :
    finrank ℝ (Submodule.span ℝ (Set.range V)) ≤ 3 := by
  classical
  have le : Submodule.span ℝ (Set.range V) ≤ Submodule.span ℝ (({V (0 - 1), V 0, V (0 + 1)} : Finset E) : Set E) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    obtain ⟨a, b, c, q⟩ := pV 0 k
    rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
    exact Submodule.mem_span_triple.2 ⟨a, b, c, q.symm⟩
  have : FiniteDimensional ℝ (Submodule.span ℝ (({V (0 - 1), V 0, V (0 + 1)} : Finset E) : Set E)) := FiniteDimensional.span_finset ℝ _
  exact (Submodule.finrank_mono le).trans ((finrank_span_finset_le_card _).trans Finset.card_le_three)

/-- the common line and the sign of the forms on it -/
theorem line [NeZero n] [NeZero m] [FiniteDimensional ℝ E] {K : ZMod n → ZMod m → Submodule ℝ E} (hn : 4 ≤ n) (hm : 4 ≤ m) (h : Side V U W F ok rim)
    (h' : Side U V W (fun r t => F t r) (fun r t => ok t r) (fun c r t => rim c t r)) (hK : Ker V U W F ok rim K) (conn : Conn ok) :
    finrank ℝ (Submodule.span ℝ (Set.range V) ⊔ Submodule.span ℝ (Set.range U) : Submodule ℝ E) = 5 ∧
      ∀ y, y ∈ Submodule.span ℝ (Set.range V) → y ∈ Submodule.span ℝ (Set.range U) → ∀ t r, ok t r → F t r y = 0 → y = 0 := by
  have hC := cmb_of_ker hn hm h hK
  have hK' : Ker U V W (fun r t => F t r) (fun r t => ok t r) (fun c r t => rim c t r) (fun r t => K t r) :=
    ⟨fun r t => hK.dim t r, fun r t => hK.u1 t r, fun r t => hK.u2 t r, fun r t => hK.v1 t r, fun r t => hK.v2 t r, fun r t => hK.w t r⟩
  have pU := planes hn hm hC h
  have pV := planes hm hn (cmb_of_ker hm hn h' hK') h'
  have mV : ∀ i, V i ∈ Submodule.span ℝ (Set.range V) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have mU : ∀ i, U i ∈ Submodule.span ℝ (Set.range U) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have sign : ∀ y, y ∈ Submodule.span ℝ (Set.range V) → y ∈ Submodule.span ℝ (Set.range U) → ∀ t r, ok t r → F t r y = 0 → y = 0 := by
    intro y y1 y2 t r o e
    choose a ha using sgn hn h pV y1
    choose b hb using sgn hm h' pU y2
    obtain ⟨s, s1, _⟩ := conn a b fun t r o => (ha t r o).symm.trans (hb r t o)
    have s0 : s = 0 := by rw [← s1 t, ← ha t r o, e, sign_zero]
    exact vzero hn h h' pV y1 fun t r o => by
      have := ha t r o
      rw [s1, s0] at this
      exact sign_eq_zero_iff.1 this
  refine ⟨le_antisymm ?_ ?_, sign⟩
  · obtain ⟨o, o1, o2, o3⟩ := meet hn hm h h' hK
    have e1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ (Set.range V)) (Submodule.span ℝ (Set.range U))
    have e2 := span_three pV
    have e3 := span_three pU
    have e4 : 0 < finrank ℝ (Submodule.span ℝ (Set.range V) ⊓ Submodule.span ℝ (Set.range U) : Submodule ℝ E) := by
      rw [Module.finrank_pos_iff_exists_ne_zero]
      exact ⟨⟨o, o1, o2⟩, fun q => o3 (congrArg Subtype.val q)⟩
    omega
  · have n1 := nz1 hm
    have n2 := nz2 hm
    have n3 := nz3 hm
    obtain ⟨j₀, hj⟩ := h.dom
    obtain ⟨k, _, _, i, _, _, ⟨⟨_, _, o3, o4⟩, _⟩, _⟩ := hj (j₀ + 3) (fun x => n3 (by linear_combination x)) (fun x => n2 (by linear_combination x)) (fun x => n1 (by linear_combination x))
    generalize j₀ + 3 + 1 = r at o3 o4
    have li : LinearIndependent ℝ ![V (i - 1), V i, V (i + 1), U (r - 1), U r] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_five] at hg
      obtain ⟨a0, a1, a2, a3, a4⟩ := ind5 hn hm h i r o3 o4 hg
      intro k
      fin_cases k
      · exact a0
      · exact a1
      · exact a2
      · exact a3
      · exact a4
    have r1 : finrank ℝ (Submodule.span ℝ (Set.range ![V (i - 1), V i, V (i + 1), U (r - 1), U r])) = 5 := by rw [finrank_span_eq_card li, Fintype.card_fin]
    rw [← r1]
    refine Submodule.finrank_mono ?_
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact Submodule.mem_sup_left (mV _)
    · exact Submodule.mem_sup_left (mV _)
    · exact Submodule.mem_sup_left (mV _)
    · exact Submodule.mem_sup_right (mU _)
    · exact Submodule.mem_sup_right (mU _)

/-- Step 4: the four sides at a cell of OK are a basis of its kernel, so each cap with a rim cell is in VV + UU -/
theorem cap_mem [NeZero n] [NeZero m] [FiniteDimensional ℝ E] {K : ZMod n → ZMod m → Submodule ℝ E} (hn : 4 ≤ n) (hm : 4 ≤ m) (h : Side V U W F ok rim)
    (h' : Side U V W (fun r t => F t r) (fun r t => ok t r) (fun c r t => rim c t r)) (hK : Ker V U W F ok rim K) (conn : Conn ok) {k : κ} {t : ZMod n} {r : ZMod m}
    (o : ok t r) (hr : rim k t r) : W k ∈ (Submodule.span ℝ (Set.range V) ⊔ Submodule.span ℝ (Set.range U) : Submodule ℝ E) := by
  have mV : ∀ i, V i ∈ Submodule.span ℝ (Set.range V) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have mU : ∀ i, U i ∈ Submodule.span ℝ (Set.range U) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have S := (line hn hm h h' hK conn).2
  obtain ⟨x, y, z, w, p⟩ := four_gen (hK.dim t r o) (hK.v1 t r o) (hK.v2 t r o) (hK.u1 t r o) (hK.u2 t r o) (fun x y z w e0 => by
    have e1 : x • V (t - 1) + y • V t = -(z • U (r - 1) + w • U r) := by linear_combination (norm := module) e0
    have e2 := S _ (Submodule.add_mem _ (Submodule.smul_mem _ x (mV (t - 1))) (Submodule.smul_mem _ y (mV t))) (by
      rw [e1]
      exact Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (mU _)) (Submodule.smul_mem _ _ (mU _)))) t r o (by
      simp only [map_add, map_smul, smul_eq_mul]
      rw [v0 h o (i := t - 1) (.inr (by ring)), v0 h o (i := t) (.inl rfl)]; ring)
    obtain ⟨x0, y0, _⟩ := ind3 hn h' t (a := x) (b := y) (c := 0) (by rw [zero_smul, add_zero]; exact e2)
    rw [e2] at e1
    obtain ⟨z0, w0, _⟩ := ind3 hm h r (a := z) (b := w) (c := 0) (by rw [zero_smul, add_zero]; exact neg_eq_zero.1 e1.symm)
    exact ⟨x0, y0, z0, w0⟩) (hK.w t r k o hr)
  rw [p]
  have g1 : x • V (t - 1) + y • V t ∈ Submodule.span ℝ (Set.range V) := Submodule.add_mem _ (Submodule.smul_mem _ _ (mV _)) (Submodule.smul_mem _ _ (mV _))
  have g2 : z • U (r - 1) + w • U r ∈ Submodule.span ℝ (Set.range U) := Submodule.add_mem _ (Submodule.smul_mem _ _ (mU _)) (Submodule.smul_mem _ _ (mU _))
  rw [show x • V (t - 1) + y • V t + z • U (r - 1) + w • U r = (x • V (t - 1) + y • V t) + (z • U (r - 1) + w • U r) by module]
  exact Submodule.add_mem _ (Submodule.mem_sup_left g1) (Submodule.mem_sup_right g2)

end

end PT4.Dim
