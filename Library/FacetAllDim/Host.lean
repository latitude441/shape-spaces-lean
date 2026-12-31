/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetAllDim.Planes
public import Library.FacetAllDim.Seg

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

THE HOST LEMMA for every r (dimension d = 4 + r of the polytope).

Steps 1 to 4 (first half): head; Here: the map x -> (F(0) x, (F(e_j) x)_j) is onto R x R^r at each cell of OK, so its kernel K(t,c) has dimension (5 + r) - (1 + r) = 4 (`ker_dim`); it contains the sides at the cell and the caps of C_T with the rim there. So by `line`, `cap_mem` the space VV + UU has dimension 5 and contains all sides and all caps of C_T [a cap without a rim cell in OK would be a multiple of each vector, by (B2)]. Step 4, second half. (B3) for the space VV + UU and the restrictions of the forms F(sg,0) gives Psi. A side or a cap w: Psi^(-1)(w*) is killed by the forms at the cells of OK where w is 0, so it is a multiple of w by (B2); the factor is positive, because at some cell of OK both are positive. Step 5. For a valid (sg,eps) the form F(sg,eps) o Psi kills the four sides at sg, so it is a multiple of T(sg), and a positive one, because both are positive at v_(t+1). Step 6 for the forms divided by these factors.
(3.2) `host_known`: if w in C2 is killed by valid T(sg,eps) with the common kernel R w, then Phi^(-1)(w*) is a multiple of w, and by (C1) a positive one.

HOST LEMMA. Let C = C_T + C2, C2 a finite set in FF_r with
(C1) each w in C2 is positive at (sg,eps) for each cell sg of A x B outside the window and each corner eps;
(C2) for each j = 1..r there are two elements l = f + b s_j, l' = f' + b' s_j of C2, f, f' in FF, b, b' /= 0, 1, f, f' independent, such that for l (and in the same way for l'):  there are cells sg with f(sg) = 0 whose forms T(sg) have the common kernel R f in FF, and cells with f(sg) + b = 0 whose forms have the common kernel R(f+b), and all (sg,eps) with eps_j = 0 in the first case, eps_j = 1 in the second case, are in Q(C). Let a GG-system for the vectors LL be given such that GG contains all T(sg,eps), sg a cell of A x B, eps a corner, that are >= 0 on LL. Then there is a linear isomorphism Phi : FF_r -> E* with Phi(x) in R_{>0} x* for x = v_t, u_c, p_j, q_j and x in C_T, and F(sg,eps) o Phi in R_{>0} T(sg,eps) for all these (sg,eps). [For r = 0 this is (B3) and Step 5.]

Step 1 (four-dimensional kernels). Let sg = (t,c) be in OK. Let Z(sg) be the common kernel of the F(sg,eps), all corners eps. Then dim Z(sg) <= 4. The forms F(sg,0), F(sg,e_1), .., F(sg,e_r) are independent: p_j* is killed by F(sg,0) and by F(sg,e_i), i /= j, not by F(sg,e_j); so in a relation the coefficients of the F(sg,e_j) are 0, and F(sg,0) /= 0. So dim Z(sg) <= (5+r) - (r+1) = 4. Z(sg) contains v_(t-1), v_t, u_(c-1), u_c and the c in C_T with sg in the rim.
(1a) u_(c-1), u_c, u_(c+1) are independent: a form of the row c kills the first two and not the third, a form of the row c+1 kills the last two and not the first, u_c /= 0. The same for the v. (1b) v_i, u_(c-1), u_c are independent: the row c has an OK cell in a column that is not i or i+1. (1c) If (i,c), (i+1,c) are in OK, then v_(i-1), v_i, v_(i+1), u_(c-1), u_c are independent: F((i,c),0) kills all but v_(i+1), F((i+1,c),0) all but v_(i-1); then (1b). So v_(i-1), v_i, u_(c-1), u_c is a basis of Z(i,c), and a vector in Z(i,c) and Z(i+1,c) is in <v_i, u_(c-1), u_c> [F((i+1,c),0) kills it and does not kill v_(i-1)]. Step 4 (the base). For sg = (t,c) in OK the restriction of F(sg,eps) to VV has the kernel <v_(t-1), v_t> and is positive at the other v, so up to a positive factor it depends only on t, not on c and eps; on UU it depends only on c. So the sign of F(sg,eps)(o*) is constant along rows and columns of OK, so on OK. It is not 0, because <v_0,v_1>, <v_1,v_2>, <v_2,v_3> meet in 0 only. So v_(t-1), v_t, u_(c-1), u_c are independent for each sg in OK [a relation gives a multiple of o* in <v_(t-1), v_t>], so they are a basis of Z(sg), and Z(sg) is in V. So each c* (c in C_T) is in V. The forms F(sg,eps)|V for the different eps have the same kernel Z(sg) and are positive at a common v, so they are proportional with positive factors. (B3), used for V and the forms F(sg,0)|V, gives Psi : FF -> V. Step 5 (all cells). Let (sg,eps) be in GG, sg any cell of A x B, also in the window. F(sg,eps) o Psi kills v_(t-1), v_t, u_(c-1), u_c and is positive at v_(t+1); so it is a positive multiple of T(sg). We scale the forms: F(sg,eps) o Psi = T(sg) for all (sg,eps) in GG. (3.2) If w in C2 is killed by valid T(sg,eps) of rank d, then Phi maps w to a positive multiple of w*. [Phi^(-1)(w*) is killed by the same forms; some (sg,eps) in GG is positive at w, by (C1).]

1. HOST LEMMA. A base (two polygons, caps C_T, a set OK of cells) with the facts (1.2), (B2), (B3), and a family C2 with (C1): positive at all OK cells at all corners, and (C2): two linking caps for each s_j. Then each system for the valid cells at the corners is a linear image of the vectors, up to positive factors.

Notes on the statements. `host_lemma : HostLemma` is the Host Lemma as stated: ANY base with (1.2), (B2), (B3), ANY family C2 (the index type need not be finite) with (C1), (C2), EVERY system. For r = 0 (C2) is empty. The forms of the system at cells of the window are used in Step 5 only.

=== STATEMENTS
* ok_valid : Cells of OK are valid at all corners
-/

/-! # Facet all dim: host

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Dim

open PT4.Red (Side Conn nz1 nz2 vp)

section

variable {n m r : ℕ} {κ Λ : Type} {B : Base n m κ} {L : Λ → FF r} {E : Type} [AddCommGroup E] [Module ℝ E] {x : Ix n m κ r Λ → E}
  {F : ZMod n → ZMod m → Finset (Fin r) → Dual ℝ E}

theorem sum_single (S : Finset (Fin r)) (j : Fin r) (s : ℝ) : ∑ i ∈ S, (s • (Pi.single j 1 : Fin r → ℝ)) i = if j ∈ S then s else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · intro q; exact absurd h q
  · exact Finset.sum_eq_zero fun i hi => by
      have : i ≠ j := fun e => h (e ▸ hi)
      simp [this]

theorem TL_base (A : Dual ℝ F5) (S : Finset (Fin r)) (e : F5) : TL A S (e, 0) = A e := by simp [TL_apply]

theorem TL_pp (A : Dual ℝ F5) (S : Finset (Fin r)) (j : Fin r) : TL A S (pp j) = if j ∈ S then 1 else 0 := by
  have := sum_single S j 1
  rw [one_smul] at this
  rw [TL_apply, pp, map_zero, zero_add, this]

theorem TL_qq {A : Dual ℝ F5} (hA : A one = 1) (S : Finset (Fin r)) (j : Fin r) : TL A S (qq j) = if j ∈ S then 0 else 1 := by
  have := sum_single S j (-1)
  rw [neg_one_smul] at this
  rw [TL_apply, qq, hA, this]
  split_ifs <;> norm_num

/-- cells of OK are valid at all corners -/
theorem ok_valid (hB : B.Good) (c1 : B.C1 L) {t : ZMod n} {c : ZMod m} (o : B.ok t c) (S : Finset (Fin r)) : B.valid L t c S := by
  rintro (i | i | k | j | j | i) <;> simp only [Base.vec]
  · rw [TL_base]; exact (hB.av t c i).1
  · rw [TL_base]; exact (hB.au t c i).1
  · rw [TL_base]; exact hB.nonneg t c o k
  · rw [TL_pp]; split_ifs <;> norm_num
  · rw [TL_qq (hB.one t c)]; split_ifs <;> norm_num
  · exact (c1 t c o S i).le

/-- Step 1: the common kernel of F(0), F(e_1), .., F(e_r) -/
noncomputable def lev (F : ZMod n → ZMod m → Finset (Fin r) → Dual ℝ E) (t : ZMod n) (c : ZMod m) : E →ₗ[ℝ] (ℝ × (Fin r → ℝ)) :=
  (F t c ∅).prod (LinearMap.pi fun j => F t c {j})

theorem mem_lev {t : ZMod n} {c : ZMod m} {y : E} : y ∈ LinearMap.ker (lev F t c) ↔ F t c ∅ y = 0 ∧ ∀ j, F t c {j} y = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, fun j => congrFun (congrArg Prod.snd h) j⟩
  · rintro ⟨h1, h2⟩
    exact Prod.ext h1 (funext h2)

theorem ker_dim [FiniteDimensional ℝ E] (hB : B.Good) (c1 : B.C1 L) (hS : B.GSys L x F) {t : ZMod n} {c : ZMod m} (o : B.ok t c) :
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

theorem mem_ker (hB : B.Good) (c1 : B.C1 L) (hS : B.GSys L x F) {t : ZMod n} {c : ZMod m} (o : B.ok t c) {i : Ix n m κ r Λ} {e : F5} (hi : B.vec L i = (e, 0))
    (he : B.A t c e = 0) : x i ∈ LinearMap.ker (lev F t c) := by
  have z : ∀ S, F t c S (x i) = 0 := fun S => ((hS.sg t c S (ok_valid hB c1 o S) i).2).2 (by rw [hi, TL_base, he])
  exact mem_lev.2 ⟨z _, fun j => z _⟩

theorem side_of (hB : B.Good) (c1 : B.C1 L) (hS : B.GSys L x F) :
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

theorem side_of' (hB : B.Good) (c1 : B.C1 L) (hS : B.GSys L x F) :
    Side (fun i => x (.u i)) (fun i => x (.v i)) (fun k => x (.cap k)) (fun c t => F t c ∅) (fun c t => B.ok t c) (fun k c t => B.rim k t c) :=
  { fv := fun c t o i => (side_of hB c1 hS).fu t c o i
    fu := fun c t o i => (side_of hB c1 hS).fv t c o i
    fw := fun c t o k => (side_of hB c1 hS).fw t c o k
    off := fun k => by obtain ⟨t, c, h⟩ := hB.off k; exact ⟨c, t, h⟩
    row := hB.col
    dom := hB.dom' }

theorem ker_of [FiniteDimensional ℝ E] (hB : B.Good) (c1 : B.C1 L) (hS : B.GSys L x F) :
    Ker (fun i => x (.v i)) (fun i => x (.u i)) (fun k => x (.cap k)) (fun t c => F t c ∅) B.ok B.rim (fun t c => LinearMap.ker (lev F t c)) :=
  { dim := fun t c o => ker_dim hB c1 hS o
    v1 := fun t c o => mem_ker hB c1 hS o (i := .v (t - 1)) rfl ((hB.av t c _).2.2 (.inr (by ring)))
    v2 := fun t c o => mem_ker hB c1 hS o (i := .v t) rfl ((hB.av t c _).2.2 (.inl rfl))
    u1 := fun t c o => mem_ker hB c1 hS o (i := .u (c - 1)) rfl ((hB.au t c _).2.2 (.inr (by ring)))
    u2 := fun t c o => mem_ker hB c1 hS o (i := .u c) rfl ((hB.au t c _).2.2 (.inl rfl))
    w := fun t c k o h => mem_ker hB c1 hS o (i := .cap k) rfl h.1 }

/-- Steps 1 to 5 -/
theorem base_iso [NeZero n] [NeZero m] [FiniteDimensional ℝ E] (hB : B.Good) (c1 : B.C1 L) (hS : B.GSys L x F) :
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
  obtain ⟨Ψ0, hΨ⟩ := hB.rigid M hM (fun i => ⟨_, mv i⟩) (fun i => ⟨_, mu i⟩) (fun k => ⟨_, mc k⟩) (fun t c => (F t c ∅).comp M.subtype) (by
    intro t c o
    have sg := hS.sg t c ∅ (ok_valid hB c1 o ∅)
    refine ⟨fun i => ?_, fun i => ?_, fun k => ?_⟩
    · have := sg (.v i); rw [Base.vec, TL_base] at this; exact this
    · have := sg (.u i); rw [Base.vec, TL_base] at this; exact this
    · have := sg (.cap k); rw [Base.vec, TL_base] at this; exact this)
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
theorem host [FiniteDimensional ℝ E] (hB : B.Good) (c1 : B.C1 L) (c2 : B.C2 L) (hS : B.GSys L x F) :
    ∃ Φ : FF r ≃ₗ[ℝ] E, (∀ i, (∀ a, i ≠ .l a) → ∃ k : ℝ, 0 < k ∧ Φ (B.vec L i) = k • x i) ∧
      ∀ t c S, B.valid L t c S → ∃ k : ℝ, 0 < k ∧ ∀ e, F t c S (Φ e) = k * TL (B.A t c) S e := by
  classical
  have : NeZero n := ⟨by have := hB.hn; omega⟩
  have : NeZero m := ⟨by have := hB.hm; omega⟩
  obtain ⟨Ψ, Hv, Hu, Hc, HF⟩ := base_iso hB c1 hS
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

end PT4.Dim
