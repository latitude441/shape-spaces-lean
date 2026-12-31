/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetAllDim.End

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

The Host Lemma, the list LL and the recovery (6.4) for a base that need not be rigid.

The rigidity (B3) of the base is used there at one place only: it gives the linear map Psi from FF onto the plane VV + UU, for the restrictions of the forms F(sg,0) of ONE system. Here this map is a hypothesis on the system (`RigFor`), and the first half of the step is a statement of its own (`plane`): the plane has dimension 5 and contains all vectors of the base. So for a base with k classes the map may belong to another base of the family.

Put d = r + 4. Let FF be the space of the functions a0 + a1 x + a2 X + a3 z + a4 Z, and FF_r = FF + R s_1 + .. + R s_r. A cell (t,c) of a base gives the form A(t,c): the value at (x_t, x_t^2, z_c, z_c^2). Step 4, one base at a time. In the proof of the Host Lemma the rigidity of the base is used at one place: it gives the linear map from FF onto the plane VV + UU. So the lemma and the lock hold for a base that is not rigid, if this map is given for the system at hand (`RigFor`).

(1.1) r = d - 4 >= 0. FF = the 5-dimensional space of the affine functions f(x,X) + g(z,Z) on R^2 x R^2. FF_r = FF + R s_1 + .. + R s_r = the affine functions on R^d with the coordinates (x,X,z,Z,s_1,..,s_r); dim FF_r = d + 1. T(y) = the form w -> w(y) on FF_r, for y in R^d. KK = {X >= x^2, Z >= z^2}, KK_r = KK x [0,1]^r. A FIBRE POINT is a point (x,x^2,z,z^2,s), s in [0,1]^r. Its CELL is sg = (x,z), its LEVEL is s. The levels eps in {0,1}^r are the CORNERS; e_1, .., e_r are the unit vectors. For w in FF_r put w(sg,s) = value at the fibre point. p_j = s_j, q_j = 1 - s_j.
(1.2) POLYGONS. A = conv{(x,x^2) : x in X^}, B = conv{(z,z^2) : z in Z^}, X^ and Z^ finite; the elements of X^ are the COLUMNS, those of Z^ the ROWS, in cyclic order. v_t and u_c are the side functions: v_t is 0 at the columns with the numbers t and t+1 and positive at the other vertices of A; the same for u_c and B. A cell of A x B is a pair (t,c) = (column, row). T(t,c) kills v_(t-1), v_t, u_(c-1), u_c (independent) and is positive at all other v, u.

HOST LEMMA. Let C = C_T + C2, C2 a finite set in FF_r with
(C1) each w in C2 is positive at (sg,eps) for each cell sg of A x B outside the window and each corner eps;
(C2) for each j = 1..r there are two elements l = f + b s_j, l' = f' + b' s_j of C2, f, f' in FF, b, b' /= 0, 1, f, f' independent, such that for l (and in the same way for l'):  there are cells sg with f(sg) = 0 whose forms T(sg) have the common kernel R f in FF, and cells with f(sg) + b = 0 whose forms have the common kernel R(f+b), and all (sg,eps) with eps_j = 0 in the first case, eps_j = 1 in the second case, are in Q(C). Let a GG-system for the vectors LL be given such that GG contains all T(sg,eps), sg a cell of A x B, eps a corner, that are >= 0 on LL. Then there is a linear isomorphism Phi : FF_r -> E* with Phi(x) in R_{>0} x* for x = v_t, u_c, p_j, q_j and x in C_T, and F(sg,eps) o Phi in R_{>0} T(sg,eps) for all these (sg,eps). [For r = 0 this is (B3) and Step 5.]

Proof. F(sg,eps) is the form of the system for T(sg,eps). It "kills" a vector if it is 0 there. We leave out the star at v_t, u_c. Step 1 (four-dimensional kernels). Let sg = (t,c) be in OK. Let Z(sg) be the common kernel of the F(sg,eps), all corners eps. Then dim Z(sg) <= 4. The forms F(sg,0), F(sg,e_1), .., F(sg,e_r) are independent: p_j* is killed by F(sg,0) and by F(sg,e_i), i /= j, not by F(sg,e_j); so in a relation the coefficients of the F(sg,e_j) are 0, and F(sg,0) /= 0. So dim Z(sg) <= (5+r) - (r+1) = 4. Z(sg) contains v_(t-1), v_t, u_(c-1), u_c and the c in C_T with sg in the rim.
(1a) u_(c-1), u_c, u_(c+1) are independent: a form of the row c kills the first two and not the third, a form of the row c+1 kills the last two and not the first, u_c /= 0. The same for the v. (1b) v_i, u_(c-1), u_c are independent: the row c has an OK cell in a column that is not i or i+1. (1c) If (i,c), (i+1,c) are in OK, then v_(i-1), v_i, v_(i+1), u_(c-1), u_c are independent: F((i,c),0) kills all but v_(i+1), F((i+1,c),0) all but v_(i-1); then (1b). So v_(i-1), v_i, u_(c-1), u_c is a basis of Z(i,c), and a vector in Z(i,c) and Z(i+1,c) is in <v_i, u_(c-1), u_c> [F((i+1,c),0) kills it and does not kill v_(i-1)]. Step 2 (planes). Let w be the vector of a domino cap in the row j at the column i. By (1c) for the rows j+1 and j-1: w = a v_i + g = a' v_i + g', g in <u_j, u_(j+1)>, g' in <u_(j-2), u_(j-1)>. CLAIM: if the row j has three dominoes as in (B2), then u_(j-2), u_(j-1), u_j, u_(j+1) are dependent. Suppose not. If a = a', then g = g' = 0, w = a v_i; the form at (t*,j) kills w and not v_i, so w = 0, which is false. So v_i is in the span of the four u. For the three columns i_1, i_2, i_3 put F_l = F((i_l,j-1),0). It kills u_(j-2), u_(j-1), v_(i_l), and x_l = F_l(u_j), y_l = F_l(u_(j+1)), F_l(v_(i_m)), m /= l, are > 0. Let a_l, b_l be the coordinates of v_(i_l) at u_j, u_(j+1). Then a_l x_l + b_l y_l = 0 and a_m x_l + b_m y_l > 0, so b_m (y_l/x_l - y_m/x_m) > 0 for m /= l. So b_l and b_m have opposite signs for each pair of three numbers, which is impossible. With at most three consecutive exceptions, all u_c lie in a space UU of dimension 3; in the same way all v_t lie in VV of dimension 3. Step 3 (dim(VV + UU) = 5). By (1c) it is >= 5. Suppose VV and UU meet in 0. Take a domino w as above. Then a = a' and g = g' by uniqueness. The vectors v_(t*-1), v_(t*), u_(j-1), u_j are independent, so they are a basis of Z(t*,j), which contains w. So a v_i is in <v_(t*-1), v_(t*)>. The form at (t*,j) kills these two and not v_i, so a = 0, and g is in <u_(j-1), u_j>, in <u_j, u_(j+1)> and in <u_(j-2), u_(j-1)>. The first two meet in <u_j> and u_j is not in the third (1a). So w = 0, which is false. So VV and UU meet in a line R o*, and V := VV + UU has dimension 5.
Step 4 (the base). For sg = (t,c) in OK the restriction of F(sg,eps) to VV has the kernel <v_(t-1), v_t> and is positive at the other v, so up to a positive factor it depends only on t, not on c and eps; on UU it depends only on c. So the sign of F(sg,eps)(o*) is constant along rows and columns of OK, so on OK. It is not 0, because <v_0,v_1>, <v_1,v_2>, <v_2,v_3> meet in 0 only. So v_(t-1), v_t, u_(c-1), u_c are independent for each sg in OK [a relation gives a multiple of o* in <v_(t-1), v_t>], so they are a basis of Z(sg), and Z(sg) is in V. So each c* (c in C_T) is in V. The forms F(sg,eps)|V for the different eps have the same kernel Z(sg) and are positive at a common v, so they are proportional with positive factors. (B3), used for V and the forms F(sg,0)|V, gives Psi : FF -> V. Step 5 (all cells). Let (sg,eps) be in GG, sg any cell of A x B, also in the window. F(sg,eps) o Psi kills v_(t-1), v_t, u_(c-1), u_c and is positive at v_(t+1); so it is a positive multiple of T(sg). We scale the forms: F(sg,eps) o Psi = T(sg) for all (sg,eps) in GG. Step 6 (segments). The p_j* are independent (Step 1), and N_0 = <p_1*, .., p_r*> meets V in 0: a vector of N_0 is killed by F(sg,0) for all sg in OK, and these forms span the dual of V. So E* = V + N_0. Write q_j* = Psi(h_j) + sum_i a_ji p_i*, h_j in FF. For sg in OK, F(sg,0) gives T(sg)(h_j) > 0. F(sg,e_j) kills q_j* and the p_i*, i /= j: T(sg)(h_j) + a_jj F(sg,e_j)(p_j*) = 0. So a_jj < 0. Scale p_j* by a positive factor: a_jj = -1. So F(sg,e_j)(p_j*) = T(sg)(h_j) for all (sg,e_j) in GG. (3.1) Let l = f + b s_j be as in (C2), l* = Psi(f*) + sum_i b_i* p_i*. The cells with f = 0, at the level 0, give T(sg)(f*) = 0; so f* = th f. The same cells at the level e_i, i /= j, give b_i* F(sg,e_i)(p_i*) = 0, so b_i* = 0. The cells with f + b = 0 at the level e_j give, by (3.1), T(sg)(th f + b_j* h_j) = 0; so th f + b_j* h_j = th' (f + b). If b_j* = 0, then th f = th' (f+b), and th = th' = 0, because f is not constant and b /= 0; so l* = 0, which is false. So h_j is in <1, f>. In the same way h_j is in <1, f'>. So h_j is a constant, and it is > 0. Scale p_j* and q_j* by the same factor: h_j = 1. Then th = th', b_j* = th b, and th /= 0. Let i /= j. Take a cell sg with f(sg) + b = 0 and the level e_i + e_j; F = F(sg,e_i+e_j). It kills l*: - th b + th b F(p_j*) = 0, so F(p_j*) = 1. It kills q_j* and p_m*, m not in {i,j}: 1 - 1 + a_ji F(p_i*) = 0, and F(p_i*) > 0. So a_ji = 0. So q_j* = Psi(1) - p_j*. Put Phi = Psi on FF, Phi(s_j) = p_j*. It is an isomorphism, Phi(p_j) = p_j*, Phi(q_j) = q_j*. For (sg,eps) in GG the form F(sg,eps) o Phi is T(sg) on FF; at s_j it is 0 if eps_j = 0, and it is 1 if eps_j = 1, because it kills q_j. So it is T(sg,eps). (3.2) If w in C2 is killed by valid T(sg,eps) of rank d, then Phi maps w to a positive multiple of w*. [Phi^(-1)(w*) is killed by the same forms; some (sg,eps) in GG is positive at w, by (C1).]

Notes on the statements. `lockK` is `Base.lock` with `GoodK` in place of `Good` and the hypothesis `RigFor`. No cited theorem.

=== STATEMENTS
* GoodK, ok_valid, Mx, RigFor, plane, base_iso, host, cell_vtx, list_np, list_det : Words (the polar side). d = r + 4. F5 = R^5 = the affine functions e0 + e1 x + e2 X + e3 z + e4 Z; FF r = F5 x R^r, the last r numbers are the coefficients of s_1, .., s_r. A base (`Base`) is a system of two polygons (side functions v_i, i in Z/n, and u_i, i in Z/m), finitely many caps in F5, and a form B.A t c on F5 for each cell (t,c); some cells are in OK. L is a finite list of further elements of FF r. The list LL of B and L: the sides, the caps, s_j, 1 - s_j, and L. `GoodK B`: the conditions on a base without the rigidity: at least 4 sides in each polygon; the signs and zeros of the sides at the cells; the four sides at a cell fix its form; no cap is negative at a cell of OK; domino caps for the rows and the columns; OK is connected; each side and each cap is known from its zeros in OK. `Mx x`: for a system of vectors x in a space E, the span of the vectors of all sides. `RigFor B x F`: one linear isomorphism of F5 onto Mx x carries the forms F(t,c) of the system at the cells of OK to positive multiples of the forms of B.
* cell_det : a form that is 0 at the four sides at a cell, at the p_j with j not in S and at the q_j with j in S is a multiple of T(sg,eps)
* base_span : a form that is 0 on the sides and on the p_j is 0
* ok_cell : The ok cells give, for an element e of FF r, the values of its two parts
* zero_cell : Each side and each cap of the base has a cell in OK where it is 0
-/

/-! # Facet k all dim: host

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Dim.K

open PT4.Dim

open PT4.Red (Side Conn nz1 nz2 vp)

/-- the facts on the base host that do not speak of rigidity: (1.2), (B2) -/
structure GoodK {n m : ℕ} {κ : Type} (B : Base n m κ) : Prop where
  hn : 4 ≤ n
  hm : 4 ≤ m
  /-- each T(t,c) is a point: its value at the constant function 1 is 1 -/
  one : ∀ t c, B.A t c one = 1
  av : ∀ t c i, 0 ≤ B.A t c (B.v i) ∧ (B.A t c (B.v i) = 0 ↔ t = i ∨ t = i + 1)
  au : ∀ t c i, 0 ≤ B.A t c (B.u i) ∧ (B.A t c (B.u i) = 0 ↔ c = i ∨ c = i + 1)
  /-- the four sides at a cell have the common annihilator ℝ T(t,c) -/
  four : ∀ t c (H : Dual ℝ F5), H (B.v (t - 1)) = 0 → H (B.v t) = 0 → H (B.u (c - 1)) = 0 → H (B.u c) = 0 → ∃ l : ℝ, H = l • B.A t c
  /-- no cap of C_T is negative at a cell of OK -/
  nonneg : ∀ t c, B.ok t c → ∀ k, 0 ≤ B.A t c (B.cap k)
  off : ∀ k, ∃ t c, B.ok t c ∧ ¬ B.rim k t c
  row : ∀ c a b, ∃ t, B.ok t c ∧ t ≠ a ∧ t ≠ b
  col : ∀ t a b, ∃ c, B.ok t c ∧ c ≠ a ∧ c ≠ b
  dom : ∃ j₀ : ZMod m, ∀ j, j ≠ j₀ → j ≠ j₀ + 1 → j ≠ j₀ + 2 → PT4.Red.Three B.ok B.rim j
  dom' : ∃ i₀ : ZMod n, ∀ i, i ≠ i₀ → i ≠ i₀ + 1 → i ≠ i₀ + 2 → PT4.Red.Three (fun c t => B.ok t c) (fun k c t => B.rim k t c) i
  conn : PT4.Red.Conn B.ok
  /-- each side and each cap of C_T is known from its cells in OK -/
  kv : ∀ i (e : F5), (∀ t c, B.ok t c → B.A t c (B.v i) = 0 → B.A t c e = 0) → ∃ l : ℝ, e = l • B.v i
  ku : ∀ i (e : F5), (∀ t c, B.ok t c → B.A t c (B.u i) = 0 → B.A t c e = 0) → ∃ l : ℝ, e = l • B.u i
  kc : ∀ k (e : F5), (∀ t c, B.rim k t c → B.A t c e = 0) → ∃ l : ℝ, e = l • B.cap k

section

variable {n m r : ℕ} {κ Λ : Type} {B : Base n m κ} {L : Λ → FF r} {E : Type} [AddCommGroup E] [Module ℝ E] {x : Ix n m κ r Λ → E}
  {F : ZMod n → ZMod m → Finset (Fin r) → Dual ℝ E}

/-- cells of OK are valid at all corners -/
theorem ok_valid (hB : GoodK B) (c1 : B.C1 L) {t : ZMod n} {c : ZMod m} (o : B.ok t c) (S : Finset (Fin r)) : B.valid L t c S := by
  rintro (i | i | k | j | j | i) <;> simp only [Base.vec]
  · rw [TL_base]; exact (hB.av t c i).1
  · rw [TL_base]; exact (hB.au t c i).1
  · rw [TL_base]; exact hB.nonneg t c o k
  · rw [TL_pp]; split_ifs <;> norm_num
  · rw [TL_qq (hB.one t c)]; split_ifs <;> norm_num
  · exact (c1 t c o S i).le

theorem ker_dim [FiniteDimensional ℝ E] (hB : GoodK B) (c1 : B.C1 L) (hS : B.GSys L x F) {t : ZMod n} {c : ZMod m} (o : B.ok t c) :
    finrank ℝ (LinearMap.ker (lev F t c)) ≤ 4 := by
  have hs : Function.Surjective (lev F t c) := by
    rintro ⟨a, b⟩
    have sg := fun S => hS.sg t c S (ok_valid hB c1 o S)
    have p0 : ∀ S j, j ∉ S → F t c S (x (.p j)) = 0 := fun S j hj => ((sg S (.p j)).2).2 (by rw [Base.vec, TL_pp]; simp [hj])
    have p1 : ∀ j, F t c {j} (x (.p j)) ≠ 0 := fun j q => by
      have := ((sg {j} (.p j)).2).1 q
      rw [Base.vec, TL_pp] at this
      simp at this
    have v1 : F t c ∅ (x (.v (t + 1))) ≠ 0 := fun q => by
      have := ((sg ∅ (.v (t + 1))).2).1 q
      rw [Base.vec, TL_base, (hB.av t c _).2] at this
      rcases this with h | h
      · exact nz1 hB.hn (by linear_combination -h)
      · exact nz2 hB.hn (by linear_combination -h)
    obtain ⟨y0, hy0⟩ : ∃ y0 : E, F t c ∅ y0 = a := ⟨(a / F t c ∅ (x (.v (t + 1)))) • x (.v (t + 1)), by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ v1]⟩
    refine ⟨y0 + ∑ j, ((b j - F t c {j} y0) / F t c {j} (x (.p j))) • x (.p j), Prod.ext ?_ (funext fun j => ?_)⟩
    · show F t c ∅ _ = a
      rw [map_add, map_sum, Finset.sum_eq_zero, add_zero, hy0]
      intro j _
      rw [map_smul, p0 ∅ j (Finset.notMem_empty j), smul_zero]
    · show F t c {j} _ = b j
      rw [map_add, map_sum, Finset.sum_eq_single j]
      · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (p1 j)]; ring
      · intro i _ hi
        rw [map_smul, p0 {j} i (fun q => hi (Finset.mem_singleton.1 q)), smul_zero]
      · intro q; exact absurd (Finset.mem_univ j) q
  have e := LinearMap.finrank_range_add_finrank_ker (lev F t c)
  rw [LinearMap.range_eq_top.2 hs, finrank_top, hS.dim] at e
  have : finrank ℝ (ℝ × (Fin r → ℝ)) = 1 + r := by simp
  omega

theorem mem_ker (hB : GoodK B) (c1 : B.C1 L) (hS : B.GSys L x F) {t : ZMod n} {c : ZMod m} (o : B.ok t c) {i : Ix n m κ r Λ} {e : F5} (hi : B.vec L i = (e, 0))
    (he : B.A t c e = 0) : x i ∈ LinearMap.ker (lev F t c) := by
  have z : ∀ S, F t c S (x i) = 0 := fun S => ((hS.sg t c S (ok_valid hB c1 o S) i).2).2 (by rw [hi, TL_base, he])
  exact mem_lev.2 ⟨z _, fun j => z _⟩

theorem side_of (hB : GoodK B) (c1 : B.C1 L) (hS : B.GSys L x F) :
    Side (fun i => x (.v i)) (fun i => x (.u i)) (fun k => x (.cap k)) (fun t c => F t c ∅) B.ok B.rim :=
  { fv := fun t c o i => by
      have := hS.sg t c ∅ (ok_valid hB c1 o ∅) (.v i)
      rw [Base.vec, TL_base, (hB.av t c i).2] at this
      exact this
    fu := fun t c o i => by
      have := hS.sg t c ∅ (ok_valid hB c1 o ∅) (.u i)
      rw [Base.vec, TL_base, (hB.au t c i).2] at this
      exact this
    fw := fun t c o k => by
      have := hS.sg t c ∅ (ok_valid hB c1 o ∅) (.cap k)
      rw [Base.vec, TL_base] at this
      exact ⟨this.1, this.2.trans ⟨fun q => ⟨q, o⟩, fun q => q.1⟩⟩
    off := hB.off
    row := hB.row
    dom := hB.dom }

theorem side_of' (hB : GoodK B) (c1 : B.C1 L) (hS : B.GSys L x F) :
    Side (fun i => x (.u i)) (fun i => x (.v i)) (fun k => x (.cap k)) (fun c t => F t c ∅) (fun c t => B.ok t c) (fun k c t => B.rim k t c) :=
  { fv := fun c t o i => (side_of hB c1 hS).fu t c o i
    fu := fun c t o i => (side_of hB c1 hS).fv t c o i
    fw := fun c t o k => (side_of hB c1 hS).fw t c o k
    off := fun k => by obtain ⟨t, c, h⟩ := hB.off k; exact ⟨c, t, h⟩
    row := hB.col
    dom := hB.dom' }

theorem ker_of [FiniteDimensional ℝ E] (hB : GoodK B) (c1 : B.C1 L) (hS : B.GSys L x F) :
    Ker (fun i => x (.v i)) (fun i => x (.u i)) (fun k => x (.cap k)) (fun t c => F t c ∅) B.ok B.rim (fun t c => LinearMap.ker (lev F t c)) :=
  { dim := fun t c o => ker_dim hB c1 hS o
    v1 := fun t c o => mem_ker hB c1 hS o (i := .v (t - 1)) rfl ((hB.av t c _).2.2 (.inr (by ring)))
    v2 := fun t c o => mem_ker hB c1 hS o (i := .v t) rfl ((hB.av t c _).2.2 (.inl rfl))
    u1 := fun t c o => mem_ker hB c1 hS o (i := .u (c - 1)) rfl ((hB.au t c _).2.2 (.inr (by ring)))
    u2 := fun t c o => mem_ker hB c1 hS o (i := .u c) rfl ((hB.au t c _).2.2 (.inl rfl))
    w := fun t c k o h => mem_ker hB c1 hS o (i := .cap k) rfl h.1 }

/-- the plane of the base in E: it depends on the vectors only -/
abbrev Mx (x : Ix n m κ r Λ → E) : Submodule ℝ E := Submodule.span ℝ (Set.range fun i => x (.v i)) ⊔ Submodule.span ℝ (Set.range fun i => x (.u i))

/-- THE RIGIDITY OF ONE SYSTEM: on the plane of the base the forms at the cells of OK are those of B, up to one linear map -/
def RigFor (B : Base n m κ) (x : Ix n m κ r Λ → E) (F : ZMod n → ZMod m → Finset (Fin r) → Dual ℝ E) : Prop :=
  ∃ Ψ0 : F5 ≃ₗ[ℝ] Mx x, ∀ t c, B.ok t c → ∃ k : ℝ, 0 < k ∧ ∀ e, F t c ∅ (Ψ0 e : E) = k * B.A t c e

/-- Steps 1 to 4: the plane has dimension 5 and contains the vectors of the base -/
theorem plane [NeZero n] [NeZero m] [FiniteDimensional ℝ E] (hB : GoodK B) (c1 : B.C1 L) (hS : B.GSys L x F) :
    finrank ℝ (Mx x) = 5 ∧ (∀ i, x (.v i) ∈ Mx x) ∧ (∀ i, x (.u i) ∈ Mx x) ∧ ∀ k, x (.cap k) ∈ Mx x := by
  have h := side_of hB c1 hS
  have h' := side_of' hB c1 hS
  have hK := ker_of hB c1 hS
  let M : Submodule ℝ E := Submodule.span ℝ (Set.range fun i => x (.v i)) ⊔ Submodule.span ℝ (Set.range fun i => x (.u i))
  have hM : finrank ℝ M = 5 := (line hB.hn hB.hm h h' hK hB.conn).1
  have mv : ∀ i, x (.v i) ∈ M := fun i => Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
  have mu : ∀ i, x (.u i) ∈ M := fun i => Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
  have mc : ∀ k, x (.cap k) ∈ M := by
    intro k
    obtain ⟨t, c, hr⟩ : ∃ t c, B.rim k t c := by
      by_contra hno
      push Not at hno
      exact not_all_mult (B.cap k) fun g => hB.kc k g fun t c hr => absurd hr (hno t c)
    exact cap_mem hB.hn hB.hm h h' hK hB.conn hr.2 hr
  exact ⟨hM, mv, mu, mc⟩

/-- Steps 1 to 5 -/
theorem base_iso [NeZero n] [NeZero m] [FiniteDimensional ℝ E] (hB : GoodK B) (c1 : B.C1 L) (hS : B.GSys L x F) (hr : RigFor B x F) :
    ∃ Ψ : F5 →ₗ[ℝ] E, (∀ i, ∃ k : ℝ, 0 < k ∧ Ψ (B.v i) = k • x (.v i)) ∧ (∀ i, ∃ k : ℝ, 0 < k ∧ Ψ (B.u i) = k • x (.u i)) ∧
      (∀ i, ∃ k : ℝ, 0 < k ∧ Ψ (B.cap i) = k • x (.cap i)) ∧ ∀ t c S, B.valid L t c S → ∃ k : ℝ, 0 < k ∧ ∀ e, F t c S (Ψ e) = k * B.A t c e := by
  have h := side_of hB c1 hS
  have h' := side_of' hB c1 hS
  have hK := ker_of hB c1 hS
  let M : Submodule ℝ E := Submodule.span ℝ (Set.range fun i => x (.v i)) ⊔ Submodule.span ℝ (Set.range fun i => x (.u i))
  have hM : finrank ℝ M = 5 := (line hB.hn hB.hm h h' hK hB.conn).1
  have mv : ∀ i, x (.v i) ∈ M := fun i => Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
  have mu : ∀ i, x (.u i) ∈ M := fun i => Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
  have mc : ∀ k, x (.cap k) ∈ M := by
    intro k
    obtain ⟨t, c, hr⟩ : ∃ t c, B.rim k t c := by
      by_contra hno
      push Not at hno
      exact not_all_mult (B.cap k) fun g => hB.kc k g fun t c hr => absurd hr (hno t c)
    exact cap_mem hB.hn hB.hm h h' hK hB.conn hr.2 hr
  obtain ⟨Ψ0, hΨ⟩ := hr
  -- one vector
  have vec : ∀ (i : Ix n m κ r Λ) (w : F5) (hi : B.vec L i = (w, 0)) (hm : x i ∈ M),
      (∀ e : F5, (∀ t c, B.ok t c → B.A t c w = 0 → B.A t c e = 0) → ∃ l : ℝ, e = l • w) → (∃ t c, B.ok t c ∧ B.A t c w ≠ 0) → ∃ k : ℝ, 0 < k ∧ (Ψ0 w : E) = k • x i := by
    intro i w hi hm hk ⟨t0, c0, o0, hne⟩
    let e : F5 := Ψ0.symm ⟨x i, hm⟩
    have he : ∀ t c, B.ok t c → ∃ k : ℝ, 0 < k ∧ F t c ∅ (x i) = k * B.A t c e := by
      intro t c o
      obtain ⟨k, kp, q⟩ := hΨ t c o
      have := q e
      rw [LinearEquiv.apply_symm_apply] at this
      exact ⟨k, kp, this⟩
    have sg : ∀ t c, B.ok t c → 0 ≤ F t c ∅ (x i) ∧ (F t c ∅ (x i) = 0 ↔ B.A t c w = 0) := by
      intro t c o
      have := hS.sg t c ∅ (ok_valid hB c1 o ∅) i
      rw [hi, TL_base] at this; exact this
    have nn : 0 ≤ B.A t0 c0 w := by
      have := ok_valid hB c1 o0 ∅ i
      rw [hi, TL_base] at this; exact this
    obtain ⟨l, hl⟩ := hk e fun t c o z => by
      obtain ⟨k, kp, q⟩ := he t c o
      rw [((sg t c o).2).2 z] at q
      exact (mul_eq_zero.1 q.symm).resolve_left kp.ne'
    have lp : 0 < l := by
      obtain ⟨k, kp, q⟩ := he t0 c0 o0
      have p1 : 0 < F t0 c0 ∅ (x i) := lt_of_le_of_ne (sg t0 c0 o0).1 fun z => hne ((sg t0 c0 o0).2.1 z.symm)
      rw [q, hl, map_smul, smul_eq_mul] at p1
      have p2 := (pos_iff_pos_of_mul_pos p1).1 kp
      exact (pos_iff_pos_of_mul_pos p2).2 (lt_of_le_of_ne nn (Ne.symm hne))
    refine ⟨l⁻¹, inv_pos.2 lp, ?_⟩
    have e1 : (Ψ0 e : E) = x i := by rw [LinearEquiv.apply_symm_apply]
    rw [hl, map_smul] at e1
    have e2 : l • (Ψ0 w : E) = x i := e1
    rw [← e2, smul_smul, inv_mul_cancel₀ lp.ne', one_smul]
  have Hv : ∀ i, ∃ k : ℝ, 0 < k ∧ (Ψ0 (B.v i) : E) = k • x (.v i) := fun i => vec (.v i) _ rfl (mv i) (hB.kv i) (by
    obtain ⟨t, o, t1, t2⟩ := hB.row 0 i (i + 1)
    exact ⟨t, 0, o, fun q => ((hB.av t 0 i).2.1 q).elim t1 t2⟩)
  have Hu : ∀ i, ∃ k : ℝ, 0 < k ∧ (Ψ0 (B.u i) : E) = k • x (.u i) := fun i => vec (.u i) _ rfl (mu i) (hB.ku i) (by
    obtain ⟨c, o, t1, t2⟩ := hB.col 0 i (i + 1)
    exact ⟨0, c, o, fun q => ((hB.au 0 c i).2.1 q).elim t1 t2⟩)
  have Hc : ∀ k, ∃ l : ℝ, 0 < l ∧ (Ψ0 (B.cap k) : E) = l • x (.cap k) := fun k => vec (.cap k) _ rfl (mc k)
    (fun e he => hB.kc k e fun t c hr => he t c hr.2 hr.1) (by
    obtain ⟨t, c, o, hn⟩ := hB.off k
    exact ⟨t, c, o, fun q => hn ⟨q, o⟩⟩)
  refine ⟨M.subtype ∘ₗ Ψ0.toLinearMap, Hv, Hu, Hc, fun t c S o => ?_⟩
  -- Step 5
  let H : Dual ℝ F5 := (F t c S).comp (M.subtype ∘ₗ Ψ0.toLinearMap)
  have H0 : ∀ (i : Ix n m κ r Λ) (w : F5) (_ : B.vec L i = (w, 0)) (_ : ∃ k : ℝ, 0 < k ∧ (Ψ0 w : E) = k • x i), B.A t c w = 0 → H w = 0 := by
    rintro i w hi ⟨k, _, q⟩ z
    show F t c S (Ψ0 w : E) = 0
    rw [q, map_smul, ((hS.sg t c S o i).2).2 (by rw [hi, TL_base, z]), smul_zero]
  obtain ⟨l, hl⟩ := hB.four t c H (H0 (.v _) _ rfl (Hv _) ((hB.av t c _).2.2 (.inr (by ring)))) (H0 (.v _) _ rfl (Hv _) ((hB.av t c _).2.2 (.inl rfl)))
    (H0 (.u _) _ rfl (Hu _) ((hB.au t c _).2.2 (.inr (by ring)))) (H0 (.u _) _ rfl (Hu _) ((hB.au t c _).2.2 (.inl rfl)))
  refine ⟨l, ?_, fun e => by show H e = _; rw [hl]; rfl⟩
  have a1 : B.A t c (B.v (t + 1)) ≠ 0 := fun q => by
    rcases (hB.av t c _).2.1 q with h | h
    · exact nz1 hB.hn (by linear_combination -h)
    · exact nz2 hB.hn (by linear_combination -h)
  have a2 : 0 < H (B.v (t + 1)) := by
    obtain ⟨k, kp, q⟩ := Hv (t + 1)
    show 0 < F t c S (Ψ0 (B.v (t + 1)) : E)
    rw [q, map_smul, smul_eq_mul]
    have sg := hS.sg t c S o (.v (t + 1))
    exact mul_pos kp (lt_of_le_of_ne sg.1 fun z => a1 (by have := sg.2.1 z.symm; rwa [Base.vec, TL_base] at this))
  rw [hl, LinearMap.smul_apply, smul_eq_mul] at a2
  exact (pos_iff_pos_of_mul_pos a2).2 (lt_of_le_of_ne (hB.av t c _).1 (Ne.symm a1))

/-- THE HOST LEMMA -/
theorem host [FiniteDimensional ℝ E] (hB : GoodK B) (c1 : B.C1 L) (c2 : B.C2 L) (hS : B.GSys L x F) (hr : RigFor B x F) :
    ∃ Φ : FF r ≃ₗ[ℝ] E, (∀ i, (∀ a, i ≠ .l a) → ∃ k : ℝ, 0 < k ∧ Φ (B.vec L i) = k • x i) ∧
      ∀ t c S, B.valid L t c S → ∃ k : ℝ, 0 < k ∧ ∀ e, F t c S (Φ e) = k * TL (B.A t c) S e := by
  classical
  have : NeZero n := ⟨by have := hB.hn; omega⟩
  have : NeZero m := ⟨by have := hB.hm; omega⟩
  obtain ⟨Ψ, Hv, Hu, Hc, HF⟩ := base_iso hB c1 hS hr
  -- the scaled forms
  have hk : ∀ t c S, ∃ k : ℝ, 0 < k ∧ (B.valid L t c S → ∀ e, F t c S (Ψ e) = k * B.A t c e) := by
    intro t c S
    by_cases o : B.valid L t c S
    · obtain ⟨k, kp, h⟩ := HF t c S o; exact ⟨k, kp, fun _ => h⟩
    · exact ⟨1, one_pos, fun q => absurd q o⟩
  choose k kp hk using hk
  have sg : ∀ t c S, B.valid L t c S → ∀ i, 0 ≤ ((k t c S)⁻¹ • F t c S) (x i) ∧ (((k t c S)⁻¹ • F t c S) (x i) = 0 ↔ TL (B.A t c) S (B.vec L i) = 0) := by
    intro t c S o i
    have := hS.sg t c S o i
    rw [LinearMap.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg (inv_pos.2 (kp t c S)).le this.1, by rw [mul_eq_zero, ← this.2]; exact ⟨fun q => q.resolve_left (inv_pos.2 (kp t c S)).ne', Or.inr⟩⟩
  have seg : Seg B L Ψ (fun j => x (.p j)) (fun j => x (.q j)) (fun i => x (.l i)) (fun t c S => (k t c S)⁻¹ • F t c S) :=
    { dim := hS.dim
      ev := hB.one
      okv := fun t c o S => ok_valid hB c1 o S
      sp := fun e he => by
        obtain ⟨l, hl⟩ := hB.kv 0 e fun t c o _ => he t c o
        obtain ⟨t, o, t1, t2⟩ := hB.row 0 0 (0 + 1)
        have := he t 0 o
        rw [hl, map_smul, smul_eq_mul] at this
        have l0 := (mul_eq_zero.1 this).resolve_right fun q => ((hB.av t 0 0).2.1 q).elim t1 t2
        rw [hl, l0, zero_smul]
      F0 := fun t c S o e => by rw [LinearMap.smul_apply, hk t c S o, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (kp t c S).ne', one_mul]
      p := fun t c S o j => by
        have := sg t c S o (.p j)
        rw [Base.vec, TL_pp] at this
        refine ⟨this.1, this.2.trans ?_⟩
        split_ifs with hj <;> simp [hj]
      q := fun t c S o j => by
        have := sg t c S o (.q j)
        rw [Base.vec, TL_qq (hB.one t c)] at this
        refine ⟨this.1, this.2.trans ?_⟩
        split_ifs with hj <;> simp [hj]
      l := fun t c S o i => sg t c S o (.l i) }
  obtain ⟨Φ, P0, Pp, Pq, PF⟩ := seg.main c1 c2
  refine ⟨Φ, ?_, fun t c S o => ⟨k t c S, kp t c S, fun e => ?_⟩⟩
  · rintro (i | i | i | j | j | i) hi
    · obtain ⟨a, b, e⟩ := Hv i; exact ⟨a, b, by rw [← e]; exact P0 _⟩
    · obtain ⟨a, b, e⟩ := Hu i; exact ⟨a, b, by rw [← e]; exact P0 _⟩
    · obtain ⟨a, b, e⟩ := Hc i; exact ⟨a, b, by rw [← e]; exact P0 _⟩
    · exact Pp j
    · exact Pq j
    · exact absurd rfl (hi i)
  · rw [← PF t c S o e, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (kp t c S).ne', one_mul]

end

section

variable {n m r : ℕ} {κ Λ : Type} {B : Base n m κ} {L : Λ → FF r}

/-- a form that is 0 at the four sides at a cell, at the p_j with j not in S and at the q_j with j in S is a multiple of T(sg,eps) -/
theorem cell_det (hB : GoodK B) (t : ZMod n) (c : ZMod m) (S : Finset (Fin r)) (H : Dual ℝ (FF r))
    (h : ∀ i, (∀ a, i ≠ .l a) → TL (B.A t c) S (B.vec L i) = 0 → H (B.vec L i) = 0) : ∃ l : ℝ, H = l • TL (B.A t c) S := by
  classical
  have h1 : ∀ i, B.A t c (B.v i) = 0 → H (B.v i, 0) = 0 := fun i hi => h (.v i) (by simp) (by rw [Base.vec, TL_base, hi])
  have h2 : ∀ i, B.A t c (B.u i) = 0 → H (B.u i, 0) = 0 := fun i hi => h (.u i) (by simp) (by rw [Base.vec, TL_base, hi])
  obtain ⟨l, hl⟩ := hB.four t c (H ∘ₗ LinearMap.inl ℝ _ _) (h1 _ ((hB.av t c _).2.2 (.inr (by ring)))) (h1 _ ((hB.av t c _).2.2 (.inl rfl)))
    (h2 _ ((hB.au t c _).2.2 (.inr (by ring)))) (h2 _ ((hB.au t c _).2.2 (.inl rfl)))
  have e1 : ∀ e, H (e, 0) = l * B.A t c e := fun e => LinearMap.congr_fun hl e
  have e2 : ∀ j, H (0, Pi.single j 1) = if j ∈ S then l else 0 := fun j => by
    split_ifs with hj
    · have := h (.q j) (by simp) (by rw [Base.vec, TL_qq (hB.one t c)]; simp [hj])
      have e : (B.vec L (.q j) : FF r) = (one, 0) - (0, Pi.single j 1) := by simp [Base.vec, qq]
      rw [e, map_sub, e1, hB.one] at this
      linarith
    · exact h (.p j) (by simp) (by rw [Base.vec, TL_pp]; simp [hj])
  refine ⟨l, LinearMap.ext fun w => ?_⟩
  have e : w = (w.1, 0) + ∑ j, w.2 j • ((0, Pi.single j 1) : FF r) := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  rw [map_add, map_sum, e1, LinearMap.smul_apply, TL_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ S)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun j => j ∉ S) fun j hj => by
    rw [map_smul, e2, ite_eq_right (Finset.mem_filter.1 hj).2, smul_zero], add_zero]
  refine Finset.sum_congr (by ext j; simp) fun j hj => ?_
  rw [map_smul, e2, ite_eq_left hj, smul_eq_mul, mul_comm]

theorem TL_ne (hB : GoodK B) (t : ZMod n) (c : ZMod m) (S : Finset (Fin r)) : TL (B.A t c) S ≠ 0 := fun h => by
  have := LinearMap.congr_fun h ((one, 0) : FF r)
  rw [TL_base, hB.one] at this
  exact one_ne_zero this

/-- (6.2): the valid cells at the corners are vertices of Q(C) -/
theorem cell_vtx (hB : GoodK B) {t : ZMod n} {c : ZMod m} {S : Finset (Fin r)} (h : B.valid L t c S) : Vtx (B.vec L) (TL (B.A t c) S) :=
  ⟨h, TL_ne hB t c S, fun H hH => cell_det hB t c S H fun i _ hi => hH i hi⟩

/-- a form that is 0 on the sides and on the p_j is 0 -/
theorem base_span (hB : GoodK B) (H : Dual ℝ (FF r)) (h : ∀ i, (∀ a, i ≠ .l a) → H (B.vec L i) = 0) : H = 0 := by
  obtain ⟨l, hl⟩ := cell_det (L := L) hB 0 0 ∅ H fun i hi _ => h i hi
  have := h (.v 1) (by simp)
  rw [hl, LinearMap.smul_apply, Base.vec, TL_base, smul_eq_mul, mul_eq_zero] at this
  obtain ⟨n1, n2, n3⟩ := two_ne hB.hn
  rcases this with h0 | h0
  · rw [hl, h0, zero_smul]
  · rcases (hB.av 0 0 1).2.1 h0 with q | q
    · exact absurd q.symm n1
    · exact absurd (by rw [q]; ring) n2

/-- the ok cells give, for an element e of FF r, the values of its two parts -/
theorem ok_cell (hB : GoodK B) (i : ZMod n) : ∃ c, B.ok i c := let ⟨c, h, _⟩ := hB.col i 0 0; ⟨c, h⟩

theorem ok_cell' (hB : GoodK B) (i : ZMod m) : ∃ t, B.ok t i := let ⟨t, h, _⟩ := hB.row i 0 0; ⟨t, h⟩

/-- each side and each cap of the base has a cell in OK where it is 0 -/
theorem zero_cell (hB : GoodK B) (i : Ix n m κ r Λ) (hi : ∀ a, i ≠ .l a) : ∃ t c S, B.ok t c ∧ TL (B.A t c) S (B.vec L i) = 0 := by
  obtain ⟨n1, n2, n3⟩ := two_ne hB.hn
  rcases i with i | i | k | j | j | a
  · obtain ⟨c, h⟩ := ok_cell hB i
    exact ⟨i, c, ∅, h, by rw [Base.vec, TL_base]; exact (hB.av _ _ _).2.2 (.inl rfl)⟩
  · obtain ⟨t, h⟩ := ok_cell' hB i
    exact ⟨t, i, ∅, h, by rw [Base.vec, TL_base]; exact (hB.au _ _ _).2.2 (.inl rfl)⟩
  · by_contra hc
    push Not at hc
    have h0 : ∀ e : F5, ∃ l : ℝ, e = l • B.cap k := fun e => hB.kc k e fun t c hr => absurd (by rw [Base.vec, TL_base]; exact hr.1) (hc t c ∅ hr.2)
    obtain ⟨l, hl⟩ := h0 one
    obtain ⟨l', hl'⟩ := h0 (B.v 0)
    have a : ∀ t c, B.A t c (B.v 0) = l' * B.A t c (B.cap k) := fun t c => by conv_lhs => rw [hl', map_smul, smul_eq_mul]
    have b : ∀ t c, l * B.A t c (B.cap k) = 1 := fun t c => by rw [← hB.one t c]; conv_rhs => rw [hl, map_smul, smul_eq_mul]
    have z : l' = 0 := by
      have h1 := a 0 0
      rw [(hB.av 0 0 0).2.2 (.inl rfl)] at h1
      have h2 := b 0 0
      rcases mul_eq_zero.1 h1.symm with q | q
      · exact q
      · rw [q, mul_zero] at h2; exact absurd h2 zero_ne_one
    have := a 2 0
    rw [z, zero_mul] at this
    rcases (hB.av 2 0 0).2.1 this with q | q
    · exact n2 q
    · exact n1 (by linear_combination q)
  · obtain ⟨c, h⟩ := ok_cell hB (0 : ZMod n)
    exact ⟨0, c, ∅, h, by rw [Base.vec, TL_pp]; simp⟩
  · obtain ⟨c, h⟩ := ok_cell hB (0 : ZMod n)
    exact ⟨0, c, {j}, h, by rw [Base.vec, TL_qq (hB.one _ _)]; simp⟩
  · exact absurd rfl (hi a)

/-- (6.2): no two elements of LL are proportional -/
theorem list_np (hB : GoodK B) (hD : B.Dist) (c1 : B.C1 L) (hL : ∀ a b, a ≠ b → ∀ l : ℝ, L b ≠ l • L a) (i j : Ix n m κ r Λ) (hij : i ≠ j) (l : ℝ) :
    B.vec L j ≠ l • B.vec L i := by
  obtain ⟨n1, n2, n3⟩ := two_ne hB.hn
  obtain ⟨m1, m2, m3⟩ := two_ne hB.hm
  have nv : ∀ i, B.v i ≠ 0 := fun i h => by
    have := (hB.av (i + 2) 0 i).2.1 (by rw [h, map_zero])
    rcases this with q | q
    · exact n2 (by linear_combination q)
    · exact n1 (by linear_combination q)
  have nu : ∀ i, B.u i ≠ 0 := fun i h => by
    have := (hB.au 0 (i + 2) i).2.1 (by rw [h, map_zero])
    rcases this with q | q
    · exact m2 (by linear_combination q)
    · exact m1 (by linear_combination q)
  have nc : ∀ k, B.cap k ≠ 0 := fun k h => hD.cv k 0 0 (by rw [h, zero_smul])
  have no : one ≠ 0 := fun h => by have := congrFun h 0; simp [one] at this
  have ns : ∀ j : Fin r, (Pi.single j 1 : Fin r → ℝ) ≠ 0 := fun j h => by have := congrFun h j; simp at this
  -- the vectors of the base are not 0
  have nz : ∀ i, B.vec L i ≠ 0 := by
    rintro (i | i | k | j | j | a) h
    · exact nv i (congrArg Prod.fst h)
    · exact nu i (congrArg Prod.fst h)
    · exact nc k (congrArg Prod.fst h)
    · exact ns j (congrArg Prod.snd h)
    · exact no (congrArg Prod.fst h)
    · obtain ⟨c, o⟩ := ok_cell hB (0 : ZMod n)
      have := c1 0 c o ∅ a
      have h' : L a = 0 := h
      rw [h', map_zero] at this
      exact lt_irrefl _ this
  have sym : ∀ i j, (∃ l : ℝ, B.vec L j = l • B.vec L i) → ∃ l : ℝ, B.vec L i = l • B.vec L j := by
    rintro i j ⟨l, h⟩
    have l0 : l ≠ 0 := by rintro rfl; exact nz j (by rw [h, zero_smul])
    exact ⟨l⁻¹, by rw [h, smul_smul, inv_mul_cancel₀ l0, one_smul]⟩
  -- pairs of the same kind, and pairs in one order
  have vv : ∀ i j, i ≠ j → ¬ ∃ l : ℝ, B.vec L (.v j) = l • B.vec L (.v i) := by
    rintro i j hij ⟨l, h⟩
    have h1 : B.v j = l • B.v i := congrArg Prod.fst h
    have a : ∀ t, t = i ∨ t = i + 1 → t = j ∨ t = j + 1 := fun t ht => (hB.av t 0 j).2.1 (by rw [h1, map_smul, (hB.av t 0 i).2.2 ht, smul_zero])
    rcases a i (.inl rfl) with q | q
    · exact hij q
    · rcases a (i + 1) (.inr rfl) with q' | q'
      · exact n2 (by linear_combination q' - q)
      · exact hij (add_right_cancel q')
  have uu : ∀ i j, i ≠ j → ¬ ∃ l : ℝ, B.vec L (.u j) = l • B.vec L (.u i) := by
    rintro i j hij ⟨l, h⟩
    have h1 : B.u j = l • B.u i := congrArg Prod.fst h
    have a : ∀ t, t = i ∨ t = i + 1 → t = j ∨ t = j + 1 := fun t ht => (hB.au 0 t j).2.1 (by rw [h1, map_smul, (hB.au 0 t i).2.2 ht, smul_zero])
    rcases a i (.inl rfl) with q | q
    · exact hij q
    · rcases a (i + 1) (.inr rfl) with q' | q'
      · exact m2 (by linear_combination q' - q)
      · exact hij (add_right_cancel q')
  have vu : ∀ i j, ¬ ∃ l : ℝ, B.vec L (.u j) = l • B.vec L (.v i) := by
    rintro i j ⟨l, h⟩
    have h1 : B.u j = l • B.v i := congrArg Prod.fst h
    have := (hB.au i (j + 2) j).2.1 (by rw [h1, map_smul, (hB.av i _ i).2.2 (.inl rfl), smul_zero])
    rcases this with q | q
    · exact m2 (by linear_combination q)
    · exact m1 (by linear_combination q)
  have cc : ∀ i j, i ≠ j → ¬ ∃ l : ℝ, B.vec L (.cap j) = l • B.vec L (.cap i) := fun i j hij ⟨l, h⟩ => hD.cc i j hij l (congrArg Prod.fst h)
  have vc : ∀ i k, ¬ ∃ l : ℝ, B.vec L (.cap k) = l • B.vec L (.v i) := fun i k ⟨l, h⟩ => hD.cv k i l (congrArg Prod.fst h)
  have uc : ∀ i k, ¬ ∃ l : ℝ, B.vec L (.cap k) = l • B.vec L (.u i) := fun i k ⟨l, h⟩ => hD.cu k i l (congrArg Prod.fst h)
  have bp : ∀ (i : Ix n m κ r Λ) (e : F5) (j : Fin r), B.vec L i = (e, 0) → ¬ ∃ l : ℝ, B.vec L (.p j) = l • B.vec L i := by
    rintro i e j hi ⟨l, h⟩
    rw [hi] at h
    exact ns j (by have := congrArg Prod.snd h; simpa [Base.vec, pp] using this)
  have bq : ∀ (i : Ix n m κ r Λ) (e : F5) (j : Fin r), B.vec L i = (e, 0) → ¬ ∃ l : ℝ, B.vec L (.q j) = l • B.vec L i := by
    rintro i e j hi ⟨l, h⟩
    rw [hi] at h
    exact ns j (by have := congrArg Prod.snd h; simpa [Base.vec, qq] using this)
  have pq : ∀ i j, ¬ ∃ l : ℝ, B.vec L (.q j) = l • B.vec L (.p i) := by
    rintro i j ⟨l, h⟩
    exact no (by have := congrArg Prod.fst h; simpa [Base.vec, pp, qq] using this)
  have pp' : ∀ i j, i ≠ j → ¬ ∃ l : ℝ, B.vec L (.p j) = l • B.vec L (.p i) := by
    rintro i j hij ⟨l, h⟩
    have := congrFun (congrArg Prod.snd h) j
    simp [Base.vec, pp, Ne.symm hij] at this
  have qq' : ∀ i j, i ≠ j → ¬ ∃ l : ℝ, B.vec L (.q j) = l • B.vec L (.q i) := by
    rintro i j hij ⟨l, h⟩
    have := congrFun (congrArg Prod.snd h) j
    simp [Base.vec, qq, Ne.symm hij] at this
  have bl : ∀ i a, (∀ b, i ≠ .l b) → ¬ ∃ l : ℝ, B.vec L (.l a) = l • B.vec L i := by
    rintro i a hi ⟨l, h⟩
    obtain ⟨t, c, S, o, z⟩ := zero_cell (L := L) hB i hi
    have := c1 t c o S a
    have h' : L a = l • B.vec L i := h
    rw [h', map_smul, z, smul_zero] at this
    exact lt_irrefl _ this
  have key : ¬ ∃ l : ℝ, B.vec L j = l • B.vec L i := by
    rcases i with i | i | i | i | i | i <;> rcases j with j | j | j | j | j | j
    · exact vv i j fun h => hij (by rw [h])
    · exact vu i j
    · exact vc i j
    · exact bp _ _ j rfl
    · exact bq _ _ j rfl
    · exact bl _ j (by simp)
    · exact fun h => vu j i (sym _ _ h)
    · exact uu i j fun h => hij (by rw [h])
    · exact uc i j
    · exact bp _ _ j rfl
    · exact bq _ _ j rfl
    · exact bl _ j (by simp)
    · exact fun h => vc j i (sym _ _ h)
    · exact fun h => uc j i (sym _ _ h)
    · exact cc i j fun h => hij (by rw [h])
    · exact bp _ _ j rfl
    · exact bq _ _ j rfl
    · exact bl _ j (by simp)
    · exact fun h => bp _ _ i rfl (sym _ _ h)
    · exact fun h => bp _ _ i rfl (sym _ _ h)
    · exact fun h => bp _ _ i rfl (sym _ _ h)
    · exact pp' i j fun h => hij (by rw [h])
    · exact pq i j
    · exact bl _ j (by simp)
    · exact fun h => bq _ _ i rfl (sym _ _ h)
    · exact fun h => bq _ _ i rfl (sym _ _ h)
    · exact fun h => bq _ _ i rfl (sym _ _ h)
    · exact fun h => pq j i (sym _ _ h)
    · exact qq' i j fun h => hij (by rw [h])
    · exact bl _ j (by simp)
    · exact fun h => bl _ i (by simp) (sym _ _ h)
    · exact fun h => bl _ i (by simp) (sym _ _ h)
    · exact fun h => bl _ i (by simp) (sym _ _ h)
    · exact fun h => bl _ i (by simp) (sym _ _ h)
    · exact fun h => bl _ i (by simp) (sym _ _ h)
    · exact fun ⟨l, h⟩ => hL i j (fun h => hij (by rw [h])) l h
  exact fun h => key ⟨l, h⟩

/-- (6.2): the sides, the segments and the caps C_T are the only common zeros of the valid cells at which they are 0 -/
theorem list_det (hB : GoodK B) (i : Ix n m κ r Λ) (hi : ∀ a, i ≠ .l a) (e : FF r)
    (h : ∀ t c S, B.ok t c → TL (B.A t c) S (B.vec L i) = 0 → TL (B.A t c) S e = 0) : ∃ l : ℝ, e = l • B.vec L i := by
  classical
  obtain ⟨n1, n2, n3⟩ := two_ne hB.hn
  -- an element of FF that is 0 at all OK cells is 0
  have zero : ∀ e : F5, (∀ t c, B.ok t c → B.A t c e = 0) → e = 0 := fun e he => by
    obtain ⟨l, hl⟩ := hB.kv 0 e fun t c o _ => he t c o
    obtain ⟨c, o⟩ := ok_cell hB (2 : ZMod n)
    have := he 2 c o
    rw [hl, map_smul, smul_eq_mul, mul_eq_zero] at this
    rcases this with q | q
    · rw [hl, q, zero_smul]
    · rcases (hB.av 2 c 0).2.1 q with q | q
      · exact absurd q n2
      · exact absurd (by linear_combination q) n1
  -- the case of an element (b,0) of the base with a cell
  have base : ∀ b : F5, B.vec L i = (b, 0) → (∀ e : F5, (∀ t c, B.ok t c → B.A t c b = 0 → B.A t c e = 0) → ∃ l : ℝ, e = l • b) → ∃ l : ℝ, e = l • B.vec L i := by
    intro b hb kb
    have h0 : ∀ t c S, B.ok t c → B.A t c b = 0 → B.A t c e.1 + ∑ j ∈ S, e.2 j = 0 := fun t c S o q => by
      rw [← TL_apply]; exact h t c S o (by rw [hb, TL_base, q])
    have h1 : ∀ t c, B.ok t c → B.A t c b = 0 → B.A t c e.1 = 0 := fun t c o q => by simpa using h0 t c ∅ o q
    obtain ⟨l, hl⟩ := kb e.1 h1
    obtain ⟨t, c, S, o, z⟩ := zero_cell (L := L) hB i hi
    rw [hb, TL_base] at z
    refine ⟨l, ?_⟩
    rw [hb]
    refine Prod.ext hl (funext fun j => ?_)
    have := h0 t c {j} o z
    rw [h1 t c o z, Finset.sum_singleton, zero_add] at this
    rw [this]; simp
  rcases i with i | i | k | j | j | a
  · exact base _ rfl (hB.kv i)
  · exact base _ rfl (hB.ku i)
  · exact base _ rfl fun e he => hB.kc k e fun t c hr => he t c hr.2 hr.1
  · have h0 : ∀ t c S, B.ok t c → j ∉ S → B.A t c e.1 + ∑ i ∈ S, e.2 i = 0 := fun t c S o q => by
      rw [← TL_apply]; exact h t c S o (by rw [Base.vec, TL_pp]; simp [q])
    have h1 : e.1 = 0 := zero _ fun t c o => by simpa using h0 t c ∅ o (by simp)
    refine ⟨e.2 j, Prod.ext (by rw [h1]; simp [Base.vec, pp]) (funext fun i => ?_)⟩
    by_cases hij : i = j
    · subst hij; simp [Base.vec, pp]
    · obtain ⟨c, o⟩ := ok_cell hB (0 : ZMod n)
      have := h0 0 c {i} o (by simpa using Ne.symm hij)
      rw [h1, map_zero, zero_add, Finset.sum_singleton] at this
      simp [Base.vec, pp, this, hij]
  · have h0 : ∀ t c S, B.ok t c → j ∈ S → B.A t c e.1 + ∑ i ∈ S, e.2 i = 0 := fun t c S o q => by
      rw [← TL_apply]; exact h t c S o (by rw [Base.vec, TL_qq (hB.one _ _)]; simp [q])
    have h1 : e.1 + e.2 j • one = 0 := zero _ fun t c o => by
      have := h0 t c {j} o (by simp)
      rw [Finset.sum_singleton] at this
      rw [map_add, map_smul, hB.one, smul_eq_mul, mul_one, this]
    refine ⟨-e.2 j, Prod.ext (by rw [eq_neg_of_add_eq_zero_left h1]; simp [Base.vec, qq]) (funext fun i => ?_)⟩
    by_cases hij : i = j
    · subst hij; simp [Base.vec, qq]
    · obtain ⟨c, o⟩ := ok_cell hB (0 : ZMod n)
      have a1 := h0 0 c {i, j} o (by simp)
      have a2 := h0 0 c {j} o (by simp)
      rw [Finset.sum_pair hij] at a1
      rw [Finset.sum_singleton] at a2
      have : e.2 i = 0 := by linarith
      simp [Base.vec, qq, this, hij]
  · exact absurd rfl (hi a)

end

end PT4.Dim.K
