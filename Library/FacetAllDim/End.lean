/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetAllDim.Pol

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
(6.2) `cell_det`: the four sides at a cell and, for each j, p_j or q_j have the common annihilator R T(sg,eps) (`Good.four`, then one coordinate for each j). So valid cells are vertices of Q(C) (`cell_vtx`). `list_det`: for the elements of the base, the cells of OK at the levels 0 and e_j (and {i,j} for q_j) leave only the multiples (kv, ku, kc of `Good`). `list_np`: pairs inside the base differ by their zeros or by the part in s; an element of C2 is positive at each cell of OK by (C1), and each element of the base is 0 at one of them (a cap has a rim cell in OK, for otherwise kc makes FF one-dimensional).
(6.4) `Base.lock`: the Host Lemma gives Phi with the right rays for the base and the right forms at the valid cells. Then induction along `Base.Kn`. Vector step: Phi^(-1)(y_a) is killed by the known forms that kill L a, so it is l L a; at a cell of OK both are positive, so l > 0. Point step: F(T) o Phi kills the known vectors of rank d at T, so it is l T; some element of the base is positive at T (they span), so l > 0.
(6.3) `IsFlower.rank0`: the vectors (1,G_i) span, so a form that kills their images kills ker h. `IsFlower.rankR`: the vectors of a facet R have rank d - 2 in the space of G, so on ker h the form is a multiple of g_R; the vector w'_R lies outside ker h and is killed by both, so the difference, a multiple of h, is 0.
`EndData.lock`: the interior point is h o J^(-1) + T(sg,0), sg in OK: the first form is positive on all but the w_f, the second one on C2 by (C1). `polar_det` gives the polytope. The facet of q0 is the zero set of h o J^(-1), the second facet at R that of g_R o J^(-1). `lock_of_sys` with `Base.lock` gives the lock.

(6.2) VERTICES. Q(C) has an interior point: a point near q0 in the interior of GA. The elements of LL that are 0 at: a fibre point at a corner, cell (t,c), level eps: v_(t-1), v_t, u_(c-1), u_c, and p_j (eps_j = 0) or q_j (eps_j = 1), rank d, and some caps;   a fibre pin: rank d by (P1);   a pin: rank d by (5.1). So all of them are vertices of Q(C). Each element of LL is the only common zero of the T(y), y a vertex of Q(C) different from the points q0 of the flowers: v_t: the cells of OK in the columns t, t+1 at all corners. At the level 0 an element f + b.s in the kernel has f constant plus a function of (x,X) [three rows], so f in R v_t; the levels e_j give b = 0. u_c: the same.   p_j: all (sg,eps), sg in OK, eps_j = 0: f = 0, and b_i = 0 for i /= j. q_j = 1 - p_j: the same with eps_j = 1. c in C_T: its rim cells in OK, all corners. Y^- (and Y^0 for r = 0), petals, linking caps: the rim cells. Y^i: its fibre pins.   c in LA: its pins. No two elements of LL are proportional: all are >= 0 on Q(C), so the factor would be positive and the zeros in Q(C) equal. v, u, p, q are different, and they do not contain both X and Z; the caps in C2 do. c in LA is positive at the rim cells of all Y^-, at the fibre pins and at the rim cells of the petals and linking caps [for c, c' in LA: the pins of c]. Y^- , Y^i, petals and linking caps are told apart by the rim cells of Y^-, of the petals and of the linking caps, and by the fibre pins. C_T is positive at all chosen points. [C_T against v, u, p, q: a cap of C_T is negative at some cell; it is a sum of two functions that are both not constant.] So P = P(C) is a d-polytope with the vertex vectors LL, by (1.3). This also shows (d).
(6.3) THE FACETS q0, q_R. At q0 exactly the w_f are 0: w'_R(q0) = 1, the Y are positive there by the choice of K', the petals and the linking caps by their discs. The w_f have rank d. So T(q0) gives a facet with the vertices w_f = de^2 J(f), and T(q0) o J = h. At q_R exactly the w_f, f in R, and w'_R are 0, rank (d-1) + 1. So T(q_R) gives a facet; it has exactly the vertices J(R) in common with the first one, so it is the second facet at this ridge, and T(q_R) o J = g_R. This is (a), (b). (6.4) LOCKED. Let a GG-system be given, GG = all facets except those of the points q0 of the flowers. The Host Lemma [(C1), (C2) hold] gives Phi with the right values at v, u, p, q, C_T and with F(sg,eps) o Phi in R_{>0} T(sg,eps) for all valid fibre points at corners. By (3.2) Phi(w) is a positive multiple of w* for w = Y^-, the petals and the linking caps (and Y^0 for r = 0). At a fibre pin ph the form F of the system kills the partners of v, v', u, u', W_1, .., W_r. So F o Phi is a multiple of T(ph) by (P1), and it is a positive one [some v_t is positive at ph, and its partner too]. So Phi^(-1)(Y^i*) is killed by the forms T(ph) of the d fibre pins of Y^i, so it is a multiple of Y^i by (5.6), and a positive one [a cell where both are positive]. At a pin y the form F kills the partners of v, v', Y^-, Y^0, .., Y^r. So F o Phi is a positive multiple of T(y) by (5.1). So for c in LA the vector Phi^(-1)(c*) is killed by the forms of the d pins of c, and it is a positive multiple of c. So Phi(x) is in R_{>0} x* for all x in LL. This is (c) for the set of all N facets, so also for each subset: a system with more forms is also a system with fewer forms.

3. `cell_det`: v_(t-1), v_t, u_(c-1), u_c and one of p_j, q_j for each j leave only the multiples of T(sg,eps). `list_det`, `list_np`: see the file. An element of C2 is no multiple of an element of the base, because (C1) makes it positive at all cells of OK, and each element of the base is 0 at one of them.
4. (6.4), `Base.lock`. Host Lemma, then induction along the order of recovery `Base.Kn`: known forms give a vector, known vectors of rank d give a form. The factors are positive, by a cell of OK or by an element of the base.
5. (6.3), `EndData.lock`. Rank at q0: the vectors of G span. Rank at q_R: the vectors of R have rank d-2 in the hyperplane, and w'_R is outside the hyperplane. The interior point is T(q0) + T(sg,0), sg in OK (the hand proof takes a point near q0).

Notes on the statements. `EndData` is the list of what D2, D5 to D12 must supply; it holds no conclusion of (6.2) to (6.4): no polytope, no facet, no rank at q0 or q_R, no interior point, no isomorphism. Its fields: `good`, `dist` (D2): the base host; `dist` says that no cap of C_T is proportional to a cap or a side, which `Good` does not say. `c1`, `c2`: (C1), (C2) of the Host Lemma. `distL`: (6.2), no two elements of C2 are proportional. `J`, `k`, `hk`: w_f is a positive multiple of J(f). `p0`, `z0`: the signs at q0. `p2`, `e2n`, `z2`: the signs at q_R. `kn`: each element of C2 is recovered in the order of (6.4); `Base.Kn` admits a form only if it is >= 0 on LL and is known from known vectors, and the form of q0 cannot be used (`hZ`). The dimension is r + 4 with r >= 0, that is every d >= 4. The lock is for EVERY system, so for every realization. Nothing here says that `EndData` exists for a flower.

=== STATEMENTS
* IsFlower, EndData, Kn, lock, lock_of_data : Words (the polar side). r = d - 4 >= 0. FF = R^5 = the affine functions e0 + e1 x + e2 X + e3 z + e4 Z; FF r = FF x R^r, the last r numbers are the coefficients of s_1, .., s_r. The form ev y on FF r is the value at the point y = (x,X,z,Z;s). KK_r is the set X >= x^2, Z >= z^2, 0 <= s_j <= 1. A cell (x,z) at the corner S is the point (x,x^2,z,z^2;1_S). A cap is an element of FF r. A base (`Base`) is a system of two polygons (side functions v_i, u_i), finitely many caps of FF, and a form B.A t c for each cell (t,c); some cells are in OK. `IsFlower r G phi h g`: the hypotheses of the strong form in the dimension d = r + 4. `EndData r G phi h g`: a good base, further caps L with C1 and C2, no two proportional, an isomorphism J, the signs of h o J^-1 and g_R o J^-1 on the list, and a proof that each L_a is recovered from the base, step by step (`Base.Kn`): from cells, and from forms that are determined by known vectors, where the form of the prescribed facet is not used.
* cell_det : a form that is 0 at the four sides at a cell, at the p_j with j not in S and at the q_j with j in S is a multiple of T(sg,eps)
* cell_vtx : (6.2): the valid cells at the corners are vertices of Q(C)
* base_span : a form that is 0 on the sides and on the p_j is 0
* ok_cell : The ok cells give, for an element e of FF r, the values of its two parts
* zero_cell : Each side and each cap of the base has a cell in OK where it is 0
* list_np : (6.2): no two elements of LL are proportional
* list_det : (6.2): the sides, the segments and the caps C_T are the only common zeros of the valid cells at which they are 0
* vtx : a known form is a vertex of Q(C), and not the marked one
* ix_finite : The names of LL are finitely many
* of_range : a form that is 0 on the hyperplane of the flower is a multiple of h
* rank0 : (6.3), the rank at q0: a form that is 0 at the vectors of G is a multiple of h
* rankR : (6.3), the rank at q_R: a form that is 0 at the vectors of R and at one vector w outside the hyperplane with g_R(w) = 0 is a multiple of g_R
-/

/-! # Facet all dim: end

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Dim

open Module

open PU6 (IsPolytope IsFace)

open PT4Fin (IsFacet)

section

variable {n m r : ℕ} {κ Λ : Type} {B : Base n m κ} {L : Λ → FF r}

/-- no two of the sides and caps of the base are proportional (v and v, u and u, v and u follow from `Good`) -/
structure Base.Dist (B : Base n m κ) : Prop where
  cc : ∀ k k', k ≠ k' → ∀ l : ℝ, B.cap k' ≠ l • B.cap k
  cv : ∀ k i, ∀ l : ℝ, B.cap k ≠ l • B.v i
  cu : ∀ k i, ∀ l : ℝ, B.cap k ≠ l • B.u i

theorem two_ne {n : ℕ} (hn : 4 ≤ n) : (1 : ZMod n) ≠ 0 ∧ (2 : ZMod n) ≠ 0 ∧ (3 : ZMod n) ≠ 0 := by
  have h : ∀ k : ℕ, 0 < k → k < n → ((k : ℕ) : ZMod n) ≠ 0 := fun k h1 h2 h3 => by
    rw [ZMod.natCast_eq_zero_iff] at h3
    exact absurd (Nat.le_of_dvd h1 h3) (by omega)
  exact ⟨by simpa using h 1 (by omega) (by omega), by simpa using h 2 (by omega) (by omega), by simpa using h 3 (by omega) (by omega)⟩

/-- a form that is 0 at the four sides at a cell, at the p_j with j not in S and at the q_j with j in S is a multiple of T(sg,eps) -/
theorem cell_det (hB : B.Good) (t : ZMod n) (c : ZMod m) (S : Finset (Fin r)) (H : Dual ℝ (FF r))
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

theorem TL_ne (hB : B.Good) (t : ZMod n) (c : ZMod m) (S : Finset (Fin r)) : TL (B.A t c) S ≠ 0 := fun h => by
  have := LinearMap.congr_fun h ((one, 0) : FF r)
  rw [TL_base, hB.one] at this
  exact one_ne_zero this

/-- (6.2): the valid cells at the corners are vertices of Q(C) -/
theorem cell_vtx (hB : B.Good) {t : ZMod n} {c : ZMod m} {S : Finset (Fin r)} (h : B.valid L t c S) : Vtx (B.vec L) (TL (B.A t c) S) :=
  ⟨h, TL_ne hB t c S, fun H hH => cell_det hB t c S H fun i _ hi => hH i hi⟩

/-- a form that is 0 on the sides and on the p_j is 0 -/
theorem base_span (hB : B.Good) (H : Dual ℝ (FF r)) (h : ∀ i, (∀ a, i ≠ .l a) → H (B.vec L i) = 0) : H = 0 := by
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
theorem ok_cell (hB : B.Good) (i : ZMod n) : ∃ c, B.ok i c := let ⟨c, h, _⟩ := hB.col i 0 0; ⟨c, h⟩

theorem ok_cell' (hB : B.Good) (i : ZMod m) : ∃ t, B.ok t i := let ⟨t, h, _⟩ := hB.row i 0 0; ⟨t, h⟩

/-- each side and each cap of the base has a cell in OK where it is 0 -/
theorem zero_cell (hB : B.Good) (i : Ix n m κ r Λ) (hi : ∀ a, i ≠ .l a) : ∃ t c S, B.ok t c ∧ TL (B.A t c) S (B.vec L i) = 0 := by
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
theorem list_np (hB : B.Good) (hD : B.Dist) (c1 : B.C1 L) (hL : ∀ a b, a ≠ b → ∀ l : ℝ, L b ≠ l • L a) (i j : Ix n m κ r Λ) (hij : i ≠ j) (l : ℝ) :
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
theorem list_det (hB : B.Good) (i : Ix n m κ r Λ) (hi : ∀ a, i ≠ .l a) (e : FF r)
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

section

variable {n m r : ℕ} {κ Λ : Type}

/-- (6.4), the order in which the vectors of C2 and the points are recovered, outside the marked facet Z (a set of names in C2). `inl i`: the ray of the vector i is known. `inr T`:
the form T, a vertex of Q(C) that is not the marked one, is known. -/
inductive Base.Kn (B : Base n m κ) (L : Λ → FF r) (Z : Set Λ) : Ix n m κ r Λ ⊕ Dual ℝ (FF r) → Prop
  /-- the vectors of the base (Host Lemma) -/
  | base (i : Ix n m κ r Λ) (h : ∀ a, i ≠ .l a) : B.Kn L Z (.inl i)
  /-- the valid cells at the corners (Host Lemma) -/
  | cell (t : ZMod n) (c : ZMod m) (S : Finset (Fin r)) (h : B.valid L t c S) : B.Kn L Z (.inr (TL (B.A t c) S))
  /-- a vector that is the only common zero of known forms, up to factors -/
  | vec (a : Λ) (P : Set (Dual ℝ (FF r))) (h : ∀ T ∈ P, B.Kn L Z (.inr T)) (h' : ∀ T ∈ P, T (L a) = 0)
      (det : ∀ e : FF r, (∀ T ∈ P, T e = 0) → ∃ l : ℝ, e = l • L a) : B.Kn L Z (.inl (.l a))
  /-- a point at which known vectors of rank d are 0 -/
  | pin (T : Dual ℝ (FF r)) (P : Set (Ix n m κ r Λ)) (h0 : ∀ i, 0 ≤ T (B.vec L i)) (hT : T ≠ 0) (hZ : ∃ i, T (B.vec L i) = 0 ∧ ∀ a ∈ Z, i ≠ .l a)
      (h : ∀ i ∈ P, B.Kn L Z (.inl i)) (h' : ∀ i ∈ P, T (B.vec L i) = 0) (det : ∀ H : Dual ℝ (FF r), (∀ i ∈ P, H (B.vec L i) = 0) → ∃ l : ℝ, H = l • T) :
      B.Kn L Z (.inr T)

variable {B : Base n m κ} {L : Λ → FF r} {Z : Set Λ}

/-- a known form is a vertex of Q(C), and not the marked one -/
theorem Base.Kn.vtx (hB : B.Good) {T : Dual ℝ (FF r)} (h : B.Kn L Z (.inr T)) : Vtx (B.vec L) T ∧ {i | T (B.vec L i) = 0} ≠ .l '' Z := by
  cases h with
  | cell t c S h =>
    refine ⟨cell_vtx hB h, fun q => ?_⟩
    have : (.v t : Ix n m κ r Λ) ∈ {i | TL (B.A t c) S (B.vec L i) = 0} := by
      show TL (B.A t c) S (B.vec L (.v t)) = 0
      rw [Base.vec, TL_base]; exact (hB.av _ _ _).2.2 (.inl rfl)
    rw [q] at this
    obtain ⟨a, -, h⟩ := this
    cases h
  | pin _ P h0 hT hZ h h' det =>
    refine ⟨⟨h0, hT, fun H hH => det H fun i hi => hH i (h' i hi)⟩, fun q => ?_⟩
    obtain ⟨i, z, hi⟩ := hZ
    have : i ∈ {i | T (B.vec L i) = 0} := z
    rw [q] at this
    obtain ⟨a, ha, e⟩ := this
    exact hi a ha e.symm

/-- (6.4): each system for the vertices of Q(C) but the marked one is the image of the list by one linear map -/
theorem Base.lock {B : Base n m κ} {L : Λ → FF r} {Z : Set Λ} (hB : B.Good) (c1 : B.C1 L) (c2 : B.C2 L) (kn : ∀ a, B.Kn L Z (.inl (.l a)))
    (E' : Type) [AddCommGroup E'] [Module ℝ E'] [FiniteDimensional ℝ E'] (hE : finrank ℝ E' = 5 + r) (y : Ix n m κ r Λ → E') (F : Dual ℝ (FF r) → Dual ℝ E')
    (h : ∀ T, Vtx (B.vec L) T → {i | T (B.vec L i) = 0} ≠ .l '' Z → ∀ i, 0 ≤ F T (y i) ∧ (F T (y i) = 0 ↔ T (B.vec L i) = 0)) :
    ∃ Φ : FF r ≃ₗ[ℝ] E', ∀ i, ∃ l : ℝ, 0 < l ∧ Φ (B.vec L i) = l • y i := by
  classical
  have sys : ∀ T, B.Kn L Z (.inr T) → ∀ i, 0 ≤ F T (y i) ∧ (F T (y i) = 0 ↔ T (B.vec L i) = 0) := fun T hT => h T (hT.vtx hB).1 (hT.vtx hB).2
  obtain ⟨Φ, hΦ, hF⟩ := host hB c1 c2 (x := y) (F := fun t c S => F (TL (B.A t c) S)) ⟨hE, fun t c S o => sys _ (.cell t c S o)⟩
  obtain ⟨c, o⟩ := ok_cell hB (0 : ZMod n)
  have all : ∀ p, B.Kn L Z p → Sum.elim (fun i => ∃ l : ℝ, 0 < l ∧ Φ (B.vec L i) = l • y i) (fun T => ∃ l : ℝ, 0 < l ∧ ∀ e, F T (Φ e) = l * T e) p := by
    intro p hp
    induction hp with
    | base i hi => exact hΦ i hi
    | cell t c S o => exact hF t c S o
    | vec a P hP h' det ih =>
      obtain ⟨l, hl⟩ := det (Φ.symm (y (.l a))) fun T hT => by
        obtain ⟨k, k0, hk⟩ := ih T hT
        have := hk (Φ.symm (y (.l a)))
        rw [Φ.apply_symm_apply, ((sys T (hP T hT) (.l a)).2).2 (h' T hT)] at this
        exact (mul_eq_zero.1 this.symm).resolve_left k0.ne'
      have e1 : y (.l a) = l • Φ (L a) := by rw [← map_smul, ← hl, Φ.apply_symm_apply]
      have v := ok_valid hB c1 o ∅
      obtain ⟨k, k0, hk⟩ := hF 0 c ∅ v
      have p0 := c1 0 c o ∅ a
      have q := sys _ (.cell 0 c ∅ v) (.l a)
      have q1 : 0 < F (TL (B.A 0 c) ∅) (y (.l a)) := lt_of_le_of_ne q.1 fun e => p0.ne' (q.2.1 e.symm)
      rw [e1, map_smul, hk, smul_eq_mul] at q1
      have l0 : 0 < l := pos_of_mul_pos_left q1 (mul_pos k0 p0).le
      refine ⟨l⁻¹, inv_pos.2 l0, ?_⟩
      show Φ (L a) = _
      rw [e1, smul_smul, inv_mul_cancel₀ l0.ne', one_smul]
    | pin T P h0 hT hZ hP h' det ih =>
      have s := sys T (.pin T P h0 hT hZ hP h' det)
      obtain ⟨l, hl⟩ := det (F T ∘ₗ Φ.toLinearMap) fun i hi => by
        obtain ⟨k, k0, hk⟩ := ih i hi
        show F T (Φ _) = 0
        rw [hk, map_smul, (s i).2.2 (h' i hi), smul_zero]
      obtain ⟨i, hi, hn⟩ : ∃ i, (∀ a, i ≠ .l a) ∧ T (B.vec L i) ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hT (base_span hB T hc)
      obtain ⟨k, k0, hk⟩ := hΦ i hi
      have e1 : l * T (B.vec L i) = k * F T (y i) := by
        have := LinearMap.congr_fun hl (B.vec L i)
        rw [LinearMap.smul_apply, smul_eq_mul] at this
        rw [← this]
        show F T (Φ _) = _
        rw [hk, map_smul, smul_eq_mul]
      have q1 : 0 < F T (y i) := lt_of_le_of_ne (s i).1 fun e => hn ((s i).2.1 e.symm)
      have q2 : 0 < l * T (B.vec L i) := by rw [e1]; exact mul_pos k0 q1
      exact ⟨l, pos_of_mul_pos_left q2 (h0 i), fun e => LinearMap.congr_fun hl e⟩
  refine ⟨Φ, fun i => ?_⟩
  rcases i with i | i | i | i | i | a
  · exact hΦ _ (by simp)
  · exact hΦ _ (by simp)
  · exact hΦ _ (by simp)
  · exact hΦ _ (by simp)
  · exact hΦ _ (by simp)
  · exact all _ (kn a)

/-- the names of LL are finitely many -/
theorem ix_finite [NeZero n] [NeZero m] [Finite κ] [Finite Λ] : Finite (Ix n m κ r Λ) := by
  have : Fintype (ZMod n) := ZMod.fintype n
  have : Fintype (ZMod m) := ZMod.fintype m
  refine Finite.of_surjective (α := ((ZMod n ⊕ ZMod m) ⊕ κ) ⊕ ((Fin r ⊕ Fin r) ⊕ Λ))
    (Sum.elim (Sum.elim (Sum.elim .v .u) .cap) (Sum.elim (Sum.elim .p .q) .l)) ?_
  rintro (i | i | i | i | i | i)
  · exact ⟨.inl (.inl (.inl i)), rfl⟩
  · exact ⟨.inl (.inl (.inr i)), rfl⟩
  · exact ⟨.inl (.inr i), rfl⟩
  · exact ⟨.inr (.inl (.inl i)), rfl⟩
  · exact ⟨.inr (.inl (.inr i)), rfl⟩
  · exact ⟨.inr (.inr i), rfl⟩

end

/-! ## 3. The interface and the end theorem -/
/-- THE INTERFACE. All that the end (6.2) to (6.4) needs from the parts D2, D5 to D12, for one flower (G, φ, h, g) in the space ℝ × ℝ^(r+4). -/
structure EndData (r : ℕ) {I : Type} (G : I → Fin (r + 4 - 1) → ℝ) (φ : (ℝ × (Fin (r + 4 - 1) → ℝ)) →ₗ[ℝ] (ℝ × (Fin (r + 4) → ℝ)))
    (h : Dual ℝ (ℝ × (Fin (r + 4) → ℝ))) (g : Set I → Dual ℝ (ℝ × (Fin (r + 4) → ℝ))) where
  n : ℕ
  m : ℕ
  κ : Type
  Λ : Type
  fκ : Finite κ
  fΛ : Finite Λ
  B : Base n m κ
  L : Λ → FF r
  /-- D2 -/
  good : B.Good
  dist : B.Dist
  /-- D12: (6.1) -/
  c1 : B.C1 L
  /-- D11 with D12: (5.8) -/
  c2 : B.C2 L
  /-- no two elements of C2 are proportional -/
  distL : ∀ a b, a ≠ b → ∀ l : ℝ, L b ≠ l • L a
  /-- D5: (4.1) -/
  J : (ℝ × (Fin (r + 4) → ℝ)) ≃ₗ[ℝ] FF r
  /-- the names of the first caps w_f and of the second caps w'_R -/
  e : I → Λ
  e2 : Set I → Λ
  k : I → ℝ
  einj : Function.Injective e
  hk : ∀ i, 0 < k i ∧ L (e i) = k i • J (φ (1, G i))
  /-- (6.3): the point q0 -/
  p0 : ∀ i, (∀ a, i ≠ .l a) → 0 < h (J.symm (B.vec L i))
  z0 : ∀ a, 0 ≤ h (J.symm (L a)) ∧ (h (J.symm (L a)) = 0 ↔ a ∈ Set.range e)
  /-- (6.3): the points q_R -/
  p2 : ∀ R, IsFacet G R → ∀ i, (∀ a, i ≠ .l a) → 0 < g R (J.symm (B.vec L i))
  e2n : ∀ R, IsFacet G R → e2 R ∉ Set.range e
  z2 : ∀ R, IsFacet G R → ∀ a, 0 ≤ g R (J.symm (L a)) ∧ (g R (J.symm (L a)) = 0 ↔ a = e2 R ∨ ∃ i ∈ R, a = e i)
  /-- D3, D7 to D11: every element of C2 is recovered, without the form of q0 -/
  kn : ∀ a, B.Kn L (Set.range e) (.inl (.l a))

/-- the hypotheses on a flower, those of `TheoremALock (r + 4)` -/
structure IsFlower (r : ℕ) {I : Type} (G : I → Fin (r + 4 - 1) → ℝ) (φ : (ℝ × (Fin (r + 4 - 1) → ℝ)) →ₗ[ℝ] (ℝ × (Fin (r + 4) → ℝ)))
    (h : Dual ℝ (ℝ × (Fin (r + 4) → ℝ))) (g : Set I → Dual ℝ (ℝ × (Fin (r + 4) → ℝ))) : Prop where
  poly : IsPolytope G
  algG : ∀ i a, IsAlgebraic ℚ (G i a)
  inj : Function.Injective φ
  algφ : ∀ i, IsAlgebraic ℚ (φ (1, G i)).1 ∧ ∀ a, IsAlgebraic ℚ ((φ (1, G i)).2 a)
  h0 : h ≠ 0
  algh : AlgForm h
  hφ : ∀ p, h (φ p) = 0
  hg : ∀ R, IsFacet G R → AlgForm (g R) ∧ ∀ i, 0 ≤ g R (φ (1, G i)) ∧ (g R (φ (1, G i)) = 0 ↔ i ∈ R)

section

variable {r : ℕ} {I : Type} [Fintype I] {G : I → Fin (r + 4 - 1) → ℝ} {φ : (ℝ × (Fin (r + 4 - 1) → ℝ)) →ₗ[ℝ] (ℝ × (Fin (r + 4) → ℝ))}
  {h : Dual ℝ (ℝ × (Fin (r + 4) → ℝ))} {g : Set I → Dual ℝ (ℝ × (Fin (r + 4) → ℝ))}

/-- a form that is 0 on the hyperplane of the flower is a multiple of h -/
theorem IsFlower.of_range (W : IsFlower r G φ h g) (H : Dual ℝ (ℝ × (Fin (r + 4) → ℝ))) (hH : ∀ p, H (φ p) = 0) : ∃ l : ℝ, H = l • h := by
  refine PT4Fin.form_unique (LinearMap.range φ) ?_ h H W.h0 ?_ ?_
  · rw [LinearMap.finrank_range_of_inj W.inj, PT4Fin.finrank_Eh]; omega
  · rintro _ ⟨p, rfl⟩; exact W.hφ p
  · rintro _ ⟨p, rfl⟩; exact hH p

/-- (6.3), the rank at q0: a form that is 0 at the vectors of G is a multiple of h -/
theorem IsFlower.rank0 (W : IsFlower r G φ h g) (H : Dual ℝ (ℝ × (Fin (r + 4) → ℝ))) (hH : ∀ i, H (φ (1, G i)) = 0) : ∃ l : ℝ, H = l • h := by
  refine W.of_range H fun p => ?_
  have h1 := PT4Fin.span_of_affine G W.poly.1
  have h2 : Submodule.span ℝ (Set.range fun i => ((1, G i) : PT4Fin.Eh (r + 4 - 1))) ≤ LinearMap.ker (H ∘ₗ φ) := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hH i
  rw [h1] at h2
  exact h2 (Submodule.mem_top (x := p))

/-- (6.3), the rank at q_R: a form that is 0 at the vectors of R and at one vector w outside the hyperplane with g_R(w) = 0 is a multiple of g_R -/
theorem IsFlower.rankR (W : IsFlower r G φ h g) {R : Set I} (hR : IsFacet G R) (w : ℝ × (Fin (r + 4) → ℝ)) (hw : h w ≠ 0) (gw : g R w = 0)
    (H : Dual ℝ (ℝ × (Fin (r + 4) → ℝ))) (hH : ∀ i ∈ R, H (φ (1, G i)) = 0) (Hw : H w = 0) : ∃ l : ℝ, H = l • g R := by
  have hr := ((PT4Fin.isFacet_iff G W.poly R).1 hR).2
  have g0 : g R ∘ₗ φ ≠ 0 := by
    intro q
    have : R = Set.univ := Set.eq_univ_of_forall fun i => ((W.hg R hR).2 i).2.1 (LinearMap.congr_fun q (1, G i))
    exact hR.2.1 this
  obtain ⟨l, hl⟩ := PT4Fin.form_unique _ hr (g R ∘ₗ φ) (H ∘ₗ φ) g0 (PT4Fin.zero_on_span G R _ fun i hi => ((W.hg R hR).2 i).2.2 hi)
    (PT4Fin.zero_on_span G R _ fun i hi => hH i hi)
  obtain ⟨c, hc⟩ := W.of_range (H - l • g R) fun p => by
    have := LinearMap.congr_fun hl p
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at this
    rw [LinearMap.sub_apply, LinearMap.smul_apply, this, sub_self]
  have := LinearMap.congr_fun hc w
  rw [LinearMap.sub_apply, LinearMap.smul_apply, Hw, gw, smul_zero, sub_zero, LinearMap.smul_apply, smul_eq_mul] at this
  rw [(mul_eq_zero.1 this.symm).resolve_right hw, zero_smul, sub_eq_zero] at hc
  exact ⟨l, hc⟩

/-- D13, (6.2) to (6.4), for one flower: the parts give the polytope, its facet, the neighbours and the lock -/
theorem EndData.lock (W : IsFlower r G φ h g) (D : EndData r G φ h g) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin (r + 4) → ℝ) (e : I → V) (J : (ℝ × (Fin (r + 4) → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin (r + 4) → ℝ))) (k : I → ℝ),
      IsPolytope v ∧ Function.Injective e ∧ IsFacet v (Set.range e) ∧ (∀ i, 0 < k i ∧ J (φ (1, G i)) = k i • ((1 : ℝ), v (e i))) ∧
      (∀ x, 0 ≤ h (J.symm (1, v x)) ∧ (h (J.symm (1, v x)) = 0 ↔ x ∈ Set.range e)) ∧
      (∀ R, IsFacet G R → (∀ x, 0 ≤ g R (J.symm (1, v x))) ∧ IsFacet v {x | g R (J.symm (1, v x)) = 0} ∧
        {x | g R (J.symm (1, v x)) = 0} ∩ Set.range e = e '' R) ∧
      LockOutside v (Set.range e) := by
  classical
  obtain ⟨n, m, κ, Λ, fκ, fΛ, B, L, hB, hD, c1, c2, hL, J, e, e2, k, einj, hk, p0, z0, p2, e2n, z2, kn⟩ := D
  have : NeZero n := ⟨by have := hB.hn; omega⟩
  have : NeZero m := ⟨by have := hB.hm; omega⟩
  have := ix_finite (n := n) (m := m) (κ := κ) (Λ := Λ) (r := r)
  have fV : Fintype (Ix n m κ r Λ) := Fintype.ofFinite _
  have hE : finrank ℝ (FF r) = r + 4 + 1 := by rw [finrank_FF]; omega
  obtain ⟨c, o⟩ := ok_cell hB (0 : ZMod n)
  have va := ok_valid hB c1 o ∅
  -- the sign of h at the list
  have T0 : ∀ i, 0 ≤ h (J.symm (B.vec L i)) := by
    rintro (i | i | i | i | i | a)
    · exact (p0 _ (by simp)).le
    · exact (p0 _ (by simp)).le
    · exact (p0 _ (by simp)).le
    · exact (p0 _ (by simp)).le
    · exact (p0 _ (by simp)).le
    · exact (z0 a).1
  have T0z : ∀ i, h (J.symm (B.vec L i)) = 0 ↔ ∃ a, i = .l (e a) := by
    intro i
    by_cases hi : ∀ a, i ≠ .l a
    · exact ⟨fun q => absurd q (p0 i hi).ne', fun ⟨a, q⟩ => absurd q (hi _)⟩
    · push Not at hi
      obtain ⟨a, rfl⟩ := hi
      refine (z0 a).2.trans ⟨fun ⟨b, q⟩ => ⟨b, by rw [q]⟩, fun ⟨b, q⟩ => ⟨b, ?_⟩⟩
      cases q; rfl
  -- an interior point
  let O : Dual ℝ (FF r) := h ∘ₗ J.symm.toLinearMap + TL (B.A 0 c) ∅
  have hO : ∀ i, 0 < O (B.vec L i) := by
    intro i
    show 0 < h (J.symm (B.vec L i)) + TL (B.A 0 c) ∅ (B.vec L i)
    by_cases hi : ∀ a, i ≠ .l a
    · exact add_pos_of_pos_of_nonneg (p0 i hi) (va i)
    · push Not at hi
      obtain ⟨a, rfl⟩ := hi
      exact add_pos_of_nonneg_of_pos (T0 _) (c1 0 c o ∅ a)
  have hs : Submodule.span ℝ (Set.range (B.vec L)) = ⊤ := by
    by_contra hc
    obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hc)
    exact f0 (base_span hB f fun i _ => hf (Submodule.subset_span ⟨i, rfl⟩))
  obtain ⟨v, J', k', hv, hJ', hfac⟩ := polar_det hE (B.vec L) O hO hs (fun i e' he => by
    by_cases hi : ∀ a, i ≠ .l a
    · exact list_det hB i hi e' fun t c S o z => he _ (cell_vtx hB (ok_valid hB c1 o S)) z
    · push Not at hi
      obtain ⟨a, rfl⟩ := hi
      cases kn a with
      | base _ q => exact absurd rfl (q a)
      | vec _ P hP h' det => exact det e' fun T hT => he T ((hP T hT).vtx hB).1 (h' T hT))
    (list_np hB hD c1 hL)
  have hv1 : ∀ x, J'.symm (1, v x) = (k' x)⁻¹ • B.vec L x := fun x => by
    rw [LinearEquiv.symm_apply_eq, map_smul, (hJ' x).2, smul_smul, inv_mul_cancel₀ (hJ' x).1.ne', one_smul]
  have val : ∀ (f : Dual ℝ (ℝ × (Fin (r + 4) → ℝ))) x, f ((J.trans J').symm (1, v x)) = (k' x)⁻¹ * f (J.symm (B.vec L x)) := fun f x => by
    show f (J.symm (J'.symm (1, v x))) = _
    rw [hv1, map_smul, map_smul, smul_eq_mul]
  have val0 : ∀ (f : Dual ℝ (ℝ × (Fin (r + 4) → ℝ))) x, f ((J.trans J').symm (1, v x)) = 0 ↔ f (J.symm (B.vec L x)) = 0 := fun f x => by
    rw [val, mul_eq_zero, or_iff_right (inv_pos.2 (hJ' x).1).ne']
  have hJe : ∀ i, J.symm (L (e i)) = k i • φ (1, G i) := fun i => by rw [(hk i).2, map_smul, J.symm_apply_apply]
  have F0 : IsFacet v (Set.range fun i => (.l (e i) : Ix n m κ r Λ)) := by
    refine (hfac _).2 ⟨h ∘ₗ J.symm.toLinearMap, ⟨T0, fun q => W.h0 ?_, fun H hH => ?_⟩, ?_⟩
    · exact LinearMap.ext fun p => by simpa using LinearMap.congr_fun q (J p)
    · obtain ⟨l, hl⟩ := W.rank0 (H ∘ₗ J.toLinearMap) fun i => by
        have := hH (.l (e i)) ((T0z _).2 ⟨i, rfl⟩)
        have q : B.vec L (.l (e i)) = k i • J (φ (1, G i)) := (hk i).2
        rw [q, map_smul, smul_eq_mul] at this
        exact (mul_eq_zero.1 this).resolve_left (hk i).1.ne'
      exact ⟨l, LinearMap.ext fun p => by simpa using LinearMap.congr_fun hl (J.symm p)⟩
    · ext x
      exact ⟨fun ⟨i, q⟩ => (T0z x).2 ⟨i, q.symm⟩, fun q => let ⟨i, q'⟩ := (T0z x).1 q; ⟨i, q'.symm⟩⟩
  refine ⟨Ix n m κ r Λ, fV, v, fun i => .l (e i), J.trans J', fun i => (k i)⁻¹ * k' (.l (e i)), hv, fun i j q => einj (Ix.l.inj q), F0, fun i => ⟨?_, ?_⟩,
    fun x => ⟨?_, ?_⟩, fun R hR => ⟨fun x => ?_, ?_, ?_⟩, ?_⟩
  · exact mul_pos (inv_pos.2 (hk i).1) (hJ' _).1
  · have q : J (φ (1, G i)) = (k i)⁻¹ • B.vec L (.l (e i)) := by
      show _ = (k i)⁻¹ • L (e i)
      rw [(hk i).2, smul_smul, inv_mul_cancel₀ (hk i).1.ne', one_smul]
    rw [LinearEquiv.trans_apply, q, map_smul, (hJ' _).2, smul_smul]
  · rw [val]; exact mul_nonneg (inv_pos.2 (hJ' x).1).le (T0 x)
  · rw [val0, T0z]; exact ⟨fun ⟨i, q⟩ => ⟨i, q.symm⟩, fun ⟨i, q⟩ => ⟨i, q.symm⟩⟩
  · rw [val]
    refine mul_nonneg (inv_pos.2 (hJ' x).1).le ?_
    by_cases hx : ∀ a, x ≠ .l a
    · exact (p2 R hR x hx).le
    · push Not at hx
      obtain ⟨a, rfl⟩ := hx
      exact (z2 R hR a).1
  · refine (hfac _).2 ⟨g R ∘ₗ J.symm.toLinearMap, ⟨fun x => ?_, fun q => ?_, fun H hH => ?_⟩, ?_⟩
    · by_cases hx : ∀ a, x ≠ .l a
      · exact (p2 R hR x hx).le
      · push Not at hx
        obtain ⟨a, rfl⟩ := hx
        exact (z2 R hR a).1
    · have := p2 R hR (.v 0) (by simp)
      have q' : g R (J.symm (B.vec L (.v 0))) = 0 := LinearMap.congr_fun q _
      exact this.ne' q'
    · obtain ⟨l, hl⟩ := W.rankR hR (J.symm (L (e2 R))) (fun q => e2n R hR ((z0 _).2.1 q)) ((z2 R hR _).2.2 (.inl rfl)) (H ∘ₗ J.toLinearMap)
        (fun i hi => by
          have := hH (.l (e i)) ((z2 R hR _).2.2 (.inr ⟨i, hi, rfl⟩))
          have q : B.vec L (.l (e i)) = k i • J (φ (1, G i)) := (hk i).2
          rw [q, map_smul, smul_eq_mul] at this
          exact (mul_eq_zero.1 this).resolve_left (hk i).1.ne')
        (by
          show H (J (J.symm (L (e2 R)))) = 0
          rw [J.apply_symm_apply]
          exact hH (.l (e2 R)) ((z2 R hR _).2.2 (.inl rfl)))
      exact ⟨l, LinearMap.ext fun p => by simpa using LinearMap.congr_fun hl (J.symm p)⟩
    · ext x; exact val0 _ x
  · ext x
    rw [Set.mem_inter_iff, Set.mem_ofPred_eq, val0]
    constructor
    · rintro ⟨q, i, rfl⟩
      rcases (z2 R hR _).2.1 q with q | ⟨j, hj, q⟩
      · exact absurd ⟨i, q⟩ (e2n R hR)
      · exact ⟨i, by rw [einj q]; exact hj, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(z2 R hR _).2.2 (.inr ⟨i, hi, rfl⟩), i, rfl⟩
  · have e1 : (Set.range fun i => (.l (e i) : Ix n m κ r Λ)) = .l '' Set.range e := by rw [← Set.range_comp]; rfl
    rw [e1]
    exact lock_of_sys hv hJ' _ fun E' _ _ _ hE' y F hF => Base.lock hB c1 c2 kn E' (by rw [hE']; omega) y F hF

end

/-- D13, the end theorem: if each flower has the data, the strong form of Theorem A holds in the dimension r + 4 -/
theorem lock_of_data (r : ℕ) (H : ∀ (I : Type) [Fintype I] (G : I → Fin (r + 4 - 1) → ℝ) (φ : (ℝ × (Fin (r + 4 - 1) → ℝ)) →ₗ[ℝ] (ℝ × (Fin (r + 4) → ℝ)))
      (h : Dual ℝ (ℝ × (Fin (r + 4) → ℝ))) (g : Set I → Dual ℝ (ℝ × (Fin (r + 4) → ℝ))), IsFlower r G φ h g → Nonempty (EndData r G φ h g)) :
    TheoremALock (r + 4) := by
  intro I _ G φ h g a1 a2 a3 a4 a5 a6 a7 a8
  have W : IsFlower r G φ h g := ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  obtain ⟨D⟩ := H I G φ h g W
  exact D.lock W

end PT4.Dim
