/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GroupWithMarkedFaces.Hosts
public import Library.FacetEveryDimension.Star
public import Library.SymmetryExactAnyDim.EveryDimension

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the choice of the vectors a^r_l in the proof of Lemma 3.4. Written from the Lean proof.

At a corner let t_0, .., t_D be the coordinates of the D + 1 facet forms, and let the last coordinate be that of the form 1. The limit star has the forms t_m and, for each edge a at the corner and each cut r of it, the form sum_i a^r_i t_(q(i)) - 1, where q lists the facets that contain the edge. The number of the cuts can depend on the edge, because free edges and mirror edges have different lists of slopes.
star_LSD. This is a star: the forms t_m and the fixed cap form give a simplex, and the cuts cut off its vertices near the edges without meeting each other, for tables that satisfy the bound TabR.
good_oneD. The host theorem says that near each star, in the space of the lists of forms, there is a non-empty open set of good stars. A list of forms near the limit star has a frame matrix near the identity. In this frame, after the addition of multiples of the cap form and with positive factors, it is again the limit star of a table, and this table depends continuously on the list. So there are good limit stars with tables as near as one likes to the given one.
goodTablesD. The set of the good tables for one corner is open, and it is dense near the given table. There are finitely many corners. So the intersection contains a table with rational coordinates.

=== STATEMENTS
* good_oneD : Let D >= 2 and let the host theorem hold for the vectors of dimension D + 2. If all tables near a table t0 satisfy the bound TabR, then in each neighbourhood of t0 there is a table whose limit star at one corner is good.
* goodTablesD : Let D >= 2 and let the host theorem hold for the vectors of dimension D + 2. If all tables near a table t0, one for each of finitely many edges, satisfy the bound TabR, then each neighbourhood of t0 contains a rational table whose limit star is a good star at each of finitely many corners.
* star_LSD : For D >= 2 and tables with the bound TabR the forms of the limit star are a star with the fixed cap form.
-/

/-! # Nameless spaces: cut star g

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PL.N2.St

export PT4.Pa (iv)

open PT4.Dm PT4.Fp PT4.Jc PT4.Syd

open PT4.Fdm (TabR TabR.rel)

open PT4.Dm.Ct (hz hz_c hz_l hz_dot s5)

open PT4.Pa (iv_mul mul_iv iv_one iv_cont eqm eqm_apply eqm_symm box box1 box_nhds)

open PT4.Fa (Reg.dot Reg.iv RQ rq_rat reg_rq su_dot su_iv rat_denseQ)

variable {D : ℕ} {J : Type} [Fintype J] {ρ : J → Type} [∀ a, Fintype (ρ a)] {η δ : ℝ} {ax : J → Fin (D + 1)} {q : J → Fin D → Fin (D + 1)}

/-- the forms of the limit star of a corner: `t_m`, and `sum_i a^r_i t_(q i) - 1` for each edge number a and each row r of that edge -/
noncomputable def LSD {D : ℕ} {J : Type} {ρ : J → Type} (q : J → Fin D → Fin (D + 1)) (τ : (a : J) → (Fin 3 ⊕ ρ a) → Fin D → ℝ) : Fin (D + 1) ⊕ (Σ a : J, Fin 3 ⊕ ρ a) → EV (D + 2)
  | .inl m => Pi.single m.castSucc 1
  | .inr ⟨a, r⟩ => ∑ i, τ a r i • (Pi.single (q a i).castSucc 1 : EV (D + 2)) - Pi.single (Fin.last (D + 1)) 1

theorem LSD_inl (q) (τ : (a : J) → (Fin 3 ⊕ ρ a) → Fin D → ℝ) (m : Fin (D + 1)) (y : EV (D + 2)) : LSD q τ (.inl m) ⬝ᵥ y = y m.castSucc := by simp [LSD]

theorem LSD_inr (q) (τ : (a : J) → (Fin 3 ⊕ ρ a) → Fin D → ℝ) (a : J) (r : Fin 3 ⊕ ρ a) (y : EV (D + 2)) : LSD q τ (.inr ⟨a, r⟩) ⬝ᵥ y = ∑ i, τ a r i * y (q a i).castSucc - y (Fin.last (D + 1)) := by
  simp [LSD, sub_dotProduct, sum_dotProduct]

theorem star_LSD (Q : QPJ ax q) (hD : 2 ≤ D) {τ : (a : J) → (Fin 3 ⊕ ρ a) → Fin D → ℝ} (hτ : ∀ a, TabR η (τ a)) : Star (hz D) (LSD q τ) := by
  have oneS : ∀ (y : EV (D + 2)), (∀ m : Fin (D + 1), 0 ≤ y m.castSucc) → ∀ a r, 4 / 5 * ∑ i, y (q a i).castSucc ≤ ∑ i, τ a r i * y (q a i).castSucc := fun y hy a r => by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ((hτ a).lo r i) (hy _)
  have one : ∀ (y : EV (D + 2)), (∀ m : Fin (D + 1), 0 ≤ y m.castSucc) → ∀ a r i, 4 / 5 * y (q a i).castSucc ≤ ∑ i, τ a r i * y (q a i).castSucc := fun y hy a r i =>
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => y (q a i).castSucc) (fun i _ => hy _) (Finset.mem_univ i)) (by norm_num)).trans (oneS y hy a r)
  have D2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  refine ⟨?_, ?_, ?_, ⟨Fin.snoc (α := fun _ => ℝ) (fun _ => 1) (D / 2), ?_, ?_⟩⟩
  · intro y h0 h1
    have a1 : ∀ m : Fin (D + 1), y m.castSucc = 0 := fun m => by have := h1 (.inl m); rwa [LSD_inl] at this
    rw [hz_dot] at h0
    simp only [a1, Finset.sum_const_zero] at h0
    funext i
    refine Fin.lastCases ?_ (fun m => a1 m) i
    show y (Fin.last (D + 1)) = 0; linarith
  · intro y y0 h0 h1 a c hc he
    have n1 : ∀ m : Fin (D + 1), 0 ≤ y m.castSucc := fun m => by have := h1 (.inl m); rwa [LSD_inl] at this
    have n2 : ∀ a r, y (Fin.last (D + 1)) ≤ ∑ i, τ a r i * y (q a i).castSucc := fun a r => by have := h1 (.inr ⟨a, r⟩); rw [LSD_inr] at this; linarith
    rw [hz_dot] at h0
    have p4 : 0 < y (Fin.last (D + 1)) := by
      have s1 := Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) => n1 m
      refine lt_of_le_of_ne (by linarith) fun k => y0 ?_
      rw [← k, mul_zero, sub_zero] at h0
      have := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => n1 m).1 h0
      funext i
      exact Fin.lastCases k.symm (fun m => this m (Finset.mem_univ m)) i
    have E : ∀ y' : EV (D + 2), a * (∑ m : Fin (D + 1), y' m.castSucc - 40 * y' (Fin.last (D + 1))) + (∑ m : Fin (D + 1), c (.inl m) * y' m.castSucc + ∑ b, ∑ r, c (.inr ⟨b, r⟩) * (∑ i, τ b r i * y' (q b i).castSucc - y' (Fin.last (D + 1)))) = 0 := fun y' => by
      have := congrArg (· ⬝ᵥ y') he
      simp only [add_dotProduct, smul_dotProduct, sum_dotProduct, zero_dotProduct, smul_eq_mul, Fintype.sum_sum_type (α₁ := Fin (D + 1)) (α₂ := (Σ a : J, Fin 3 ⊕ ρ a)), Fintype.sum_sigma, LSD_inl, LSD_inr, hz_dot] at this
      exact this
    have e4 := E (Pi.single (Fin.last (D + 1)) 1)
    have ne4 : ∀ m : Fin (D + 1), (Pi.single (Fin.last (D + 1)) 1 : EV (D + 2)) m.castSucc = 0 := fun m => Pi.single_eq_of_ne (Fin.castSucc_lt_last m).ne 1
    simp only [ne4, Pi.single_eq_same, mul_zero, Finset.sum_const_zero, zero_sub, mul_one, zero_add, mul_neg, Finset.sum_neg_distrib] at e4
    have em : ∀ m : Fin (D + 1), a + (c (.inl m) + ∑ b, ∑ r, c (.inr ⟨b, r⟩) * ∑ i, τ b r i * (if q b i = m then 1 else 0)) = 0 := fun m => by
      have := E (Pi.single m.castSucc 1)
      have k4 : (Pi.single m.castSucc 1 : EV (D + 2)) (Fin.last (D + 1)) = 0 := Pi.single_eq_of_ne (Fin.castSucc_lt_last m).ne' 1
      have km : ∀ m' : Fin (D + 1), (Pi.single m.castSucc 1 : EV (D + 2)) m'.castSucc = if m' = m then 1 else 0 := fun m' => by
        rw [Pi.single_apply]; simp
      simp only [k4, km, mul_zero, sub_zero, Finset.sum_ite_eq', Finset.mem_univ, mul_ite, mul_one, ite_true] at this
      simpa only [mul_ite, mul_one, mul_zero] using this
    by_cases k : ∃ a0 r0, c (.inr ⟨a0, r0⟩) ≠ 0
    · obtain ⟨a0, r0, hr⟩ := k
      have t0 : ∑ i, τ a0 r0 i * y (q a0 i).castSucc = y (Fin.last (D + 1)) := by
        by_contra q'; exact hr (hc _ (by rw [LSD_inr]; exact sub_ne_zero.2 q'))
      have big : 36 * y (Fin.last (D + 1)) ≤ y (ax a0).castSucc := by
        rw [Q.split a0 fun m => y m.castSucc] at h0
        have b0 := oneS y n1 a0 r0
        rw [t0] at b0; linarith
      have c0 : ∀ b, b ≠ a0 → ∀ r, c (.inr ⟨b, r⟩) = 0 := fun b hb r => hc _ (by
        rw [LSD_inr]
        obtain ⟨i, hi⟩ := Q.other hb
        have := one y n1 b r i
        rw [hi] at this; intro z; linarith)
      have ca : c (.inl (ax a0)) = 0 := hc _ (by rw [LSD_inl]; intro z; linarith)
      have sb : ∀ g : (b : J) → (Fin 3 ⊕ ρ b) → ℝ, ∑ b, ∑ r, c (.inr ⟨b, r⟩) * g b r = ∑ r, c (.inr ⟨a0, r⟩) * g a0 r := fun g =>
        Finset.sum_eq_single a0 (fun b _ hb => Finset.sum_eq_zero fun r _ => by rw [c0 b hb r, zero_mul]) (by simp)
      have a00 : a = 0 := by
        have := em (ax a0)
        rw [sb, ca] at this
        simpa [Q.ne a0] using this
      have key := (hτ a0).rel (z := fun i => y (q a0 i).castSucc / y (Fin.last (D + 1))) (d := fun i => c (.inl (q a0 i))) (g := fun r => c (.inr ⟨a0, r⟩)) (fun i => div_nonneg (n1 _) p4.le)
        (fun r => by simp only [mul_div_assoc']; rw [← Finset.sum_div, one_le_div p4]; exact n2 a0 r)
        (fun i hi => hc _ (by rw [LSD_inl]; intro z; exact hi (by simp only [z, zero_div])))
        (fun r hr' => hc _ (by
          rw [LSD_inr]; intro z; apply hr'
          simp only [mul_div_assoc']; rw [← Finset.sum_div, sub_eq_zero.1 z, div_self p4.ne']))
        (fun i => by
          have := em (q a0 i)
          rw [sb, a00, zero_add] at this
          simpa [(Q.inj a0).eq_iff] using this)
      exact absurd (key r0) hr
    · push Not at k
      simp only [k, Finset.sum_const_zero, zero_mul, neg_zero, add_zero] at e4 em
      have a00 : a = 0 := by linarith
      refine ⟨a00, ?_⟩
      rintro (m | ⟨b, r⟩)
      · have := em m; rwa [a00, zero_add] at this
      · exact k b r
  · rintro (m | ⟨a, r⟩)
    · let y : EV (D + 2) := Fin.snoc (α := fun _ => ℝ) (fun m' : Fin (D + 1) => if m' = m then 0 else 1) ((D : ℝ) / 40)
      have y4 : y (Fin.last (D + 1)) = (D : ℝ) / 40 := Fin.snoc_last (α := fun _ => ℝ) _ _
      have ym : ∀ m' : Fin (D + 1), y m'.castSucc = if m' = m then 0 else 1 := fun m' => Fin.snoc_castSucc (α := fun _ => ℝ) _ _ m'
      have yn : ∀ m' : Fin (D + 1), 0 ≤ y m'.castSucc := fun m' => by rw [ym]; split_ifs <;> norm_num
      have ys : ∑ m' : Fin (D + 1), y m'.castSucc = D := by
        simp only [ym]
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; simp
      refine ⟨y, ?_, by rw [LSD_inl, ym]; simp, ?_⟩
      · rw [hz_dot, y4, ys]; ring
      · rintro (m' | ⟨a, r⟩) hne
        · rw [LSD_inl, ym, ite_eq_right fun k => hne (by rw [k])]; exact one_pos
        · rw [LSD_inr, y4]
          have b1 := oneS y yn a r
          rw [Q.split a fun m => y m.castSucc] at ys
          have b2 : y (ax a).castSucc ≤ 1 := by rw [ym]; split_ifs <;> norm_num
          linarith
    · obtain ⟨z, z0, z1, z2⟩ := (hτ a).fac r
      have zs : ∑ i, z i ≤ 5 / 4 := by
        have : 4 / 5 * ∑ i, z i ≤ ∑ i, τ a r i * z i := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ((hτ a).lo r i) (z0 i).le
        linarith
      let g : Fin (D + 1) → ℝ := fun m => Option.elim ((Equiv.ofBijective _ (Q.bij a)).symm m) (40 - ∑ i, z i) z
      have gi : ∀ i, g (q a i) = z i := fun i => by
        have : (Equiv.ofBijective _ (Q.bij a)).symm (q a i) = some i := by rw [Equiv.symm_apply_eq]; rfl
        show Option.elim _ _ _ = _; rw [this]; rfl
      have ga : g (ax a)  = 40 - ∑ i, z i := by
        have : (Equiv.ofBijective _ (Q.bij a)).symm (ax a) = none := by rw [Equiv.symm_apply_eq]; rfl
        show Option.elim _ _ _ = _; rw [this]; rfl
      let y : EV (D + 2) := Fin.snoc (α := fun _ => ℝ) g 1
      have y4 : y (Fin.last (D + 1)) = 1 := Fin.snoc_last (α := fun _ => ℝ) 1 g
      have ym : ∀ m : Fin (D + 1), y m.castSucc = g m := fun m => Fin.snoc_castSucc (α := fun _ => ℝ) 1 g m
      have gp : ∀ m, 0 < g m := fun m => by
        rcases Q.cases a m with rfl | ⟨i, rfl⟩
        · rw [ga]; linarith
        · rw [gi]; exact z0 i
      refine ⟨y, ?_, ?_, ?_⟩
      · rw [hz_dot, y4]; simp only [ym]; rw [Q.split a, ga]; simp only [gi]; ring
      · rw [LSD_inr, y4]; simp only [ym, gi]; linarith
      · rintro (m | ⟨a', r'⟩) hne
        · rw [LSD_inl, ym]; exact gp m
        · rw [LSD_inr, y4]
          by_cases h : a' = a
          · subst h
            simp only [ym, gi]
            have := z2 r' fun k => hne (by rw [k])
            linarith
          · obtain ⟨i, hi⟩ := Q.other h
            have := one y (fun m => by rw [ym]; exact (gp m).le) a' r' i
            rw [hi, ym, ga] at this; linarith
  · rw [hz_dot, Fin.snoc_last (α := fun _ => ℝ)]
    simp only [Fin.snoc_castSucc (α := fun _ => ℝ), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    linarith
  · rintro (m | ⟨a, r⟩)
    · rw [LSD_inl, Fin.snoc_castSucc (α := fun _ => ℝ)]; exact one_pos
    · have b1 := oneS (Fin.snoc (α := fun _ => ℝ) (fun _ => 1) ((D : ℝ) / 2)) (fun m => by rw [Fin.snoc_castSucc (α := fun _ => ℝ)]; exact zero_le_one) a r
      rw [LSD_inr, Fin.snoc_last (α := fun _ => ℝ)]
      simp only [Fin.snoc_castSucc (α := fun _ => ℝ), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at b1 ⊢
      linarith

theorem LSD_cont : Continuous (LSD (ρ := ρ) q) := by
  refine continuous_pi fun e => ?_
  rcases e with m | ⟨a, r⟩
  · exact continuous_const
  · unfold LSD; fun_prop

/-- the coordinates of the forms -/
theorem LSD_a (Q : QPJ ax q) (τ : (a : J) → (Fin 3 ⊕ ρ a) → Fin D → ℝ) (a : J) (r : Fin 3 ⊕ ρ a) : LSD q τ (.inr ⟨a, r⟩) (ax a).castSucc = 0 := by
  have : ((ax a).castSucc : Fin (D + 2)) ≠ Fin.last (D + 1) := (Fin.castSucc_lt_last _).ne
  simp only [LSD, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [ite_eq_right this, sub_zero]
  exact Finset.sum_eq_zero fun i _ => by rw [ite_eq_right fun k => Q.ne a i (Fin.castSucc_injective _ k).symm, mul_zero]

theorem LSD_q (Q : QPJ ax q) (τ : (a : J) → (Fin 3 ⊕ ρ a) → Fin D → ℝ) (a : J) (r : Fin 3 ⊕ ρ a) (i : Fin D) : LSD q τ (.inr ⟨a, r⟩) (q a i).castSucc = τ a r i := by
  have : ((q a i).castSucc : Fin (D + 2)) ≠ Fin.last (D + 1) := (Fin.castSucc_lt_last _).ne
  simp only [LSD, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [ite_eq_right this, sub_zero, Finset.sum_eq_single i (fun i' _ h => by rw [ite_eq_right fun k => h (Q.inj a (Fin.castSucc_injective _ k)).symm, mul_zero]) (by simp)]
  simp

theorem LSD_4 (τ : (a : J) → (Fin 3 ⊕ ρ a) → Fin D → ℝ) (a : J) (r : Fin 3 ⊕ ρ a) : LSD q τ (.inr ⟨a, r⟩) (Fin.last (D + 1)) = -1 := by
  have : ∀ m : Fin (D + 1), (Fin.last (D + 1) : Fin (D + 2)) ≠ m.castSucc := fun m => (Fin.castSucc_lt_last _).ne'
  simp only [LSD, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (this _), mul_zero]]; simp

/-- the frame of a list of forms -/
noncomputable def Fr (p : Fin (D + 1) ⊕ (Σ a : J, Fin 3 ⊕ ρ a) → EV (D + 2)) : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ :=
  fun i => Fin.lastCases (motive := fun _ => EV (D + 2)) ((1 / 40 : ℝ) • (∑ m : Fin (D + 1), p (.inl m) - hz D)) (fun m : Fin (D + 1) => p (.inl m)) i

theorem Fr_c (p : Fin (D + 1) ⊕ (Σ a : J, Fin 3 ⊕ ρ a) → EV (D + 2)) (m : Fin (D + 1)) : Fr p m.castSucc = p (.inl m) := by
  unfold Fr; rw [Fin.lastCases_castSucc]

theorem Fr_4 (p : Fin (D + 1) ⊕ (Σ a : J, Fin 3 ⊕ ρ a) → EV (D + 2)) : Fr p (Fin.last (D + 1)) = (1 / 40 : ℝ) • (∑ m : Fin (D + 1), p (.inl m) - hz D) := by
  unfold Fr; rw [Fin.lastCases_last]

theorem Fr_cont : Continuous (Fr (D := D) (J := J) (ρ := ρ)) := by
  refine continuous_matrix fun i j => ?_
  refine Fin.lastCases ?_ (fun m => ?_) i
  · have : (fun p : Fin (D + 1) ⊕ (Σ a : J, Fin 3 ⊕ ρ a) → EV (D + 2) => Fr p (Fin.last (D + 1)) j) = fun p => (1 / 40 : ℝ) * (∑ m : Fin (D + 1), p (.inl m) j - hz D j) := by
      funext p; rw [show Fr p (Fin.last (D + 1)) = _ from Fr_4 p]; simp
    rw [this]; fun_prop
  · have : (fun p : Fin (D + 1) ⊕ (Σ a : J, Fin 3 ⊕ ρ a) → EV (D + 2) => Fr p m.castSucc j) = fun p => p (.inl m) j := by funext p; rw [Fr_c]
    rw [this]; fun_prop

theorem Fr_hz (p : Fin (D + 1) ⊕ (Σ a : J, Fin 3 ⊕ ρ a) → EV (D + 2)) : hz D ᵥ* Fr p = hz D := by
  funext j
  have h4 : Fr p (Fin.last (D + 1)) j = (1 / 40 : ℝ) * (∑ m : Fin (D + 1), p (.inl m) j - hz D j) := by rw [Fr_4]; simp
  show ∑ i, hz D i * Fr p i j = hz D j
  rw [Fin.sum_univ_castSucc, h4, hz_l]
  simp only [hz_c, one_mul, Fr_c]
  ring

theorem Fr_LS (τ : (a : J) → (Fin 3 ⊕ ρ a) → Fin D → ℝ) : Fr (LSD q τ) = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun m => ?_) i
  · rw [Fr_4]
    simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, LSD, Matrix.one_apply, smul_eq_mul]
    refine Fin.lastCases ?_ (fun m => ?_) j
    · rw [hz_l, Finset.sum_eq_zero fun m _ => Pi.single_eq_of_ne (Fin.castSucc_lt_last m).ne' 1]; norm_num
    · rw [hz_c, Finset.sum_eq_single m (fun m' _ h => Pi.single_eq_of_ne (fun k => h (Fin.castSucc_injective _ k).symm) 1) (by simp), Pi.single_eq_same, sub_self, mul_zero, ite_eq_right (Fin.castSucc_lt_last m).ne']
  · rw [Fr_c]; simp [LSD, Matrix.one_apply, Pi.single_apply, eq_comm]

/-- the numbers `c(p)` for the host lemma, chosen so that the cuts have no part at their axis -/
noncomputable def cc (ax : J → Fin (D + 1)) (p : Fin (D + 1) ⊕ (Σ a : J, Fin 3 ⊕ ρ a) → EV (D + 2)) : Fin (D + 1) ⊕ (Σ a : J, Fin 3 ⊕ ρ a) → ℝ
  | .inl _ => 0
  | .inr ⟨a, r⟩ => -(p (.inr ⟨a, r⟩) ⬝ᵥ fun i => iv (Fr p) i (ax a).castSucc)

noncomputable def gg (ax : J → Fin (D + 1)) (p : Fin (D + 1) ⊕ (Σ a : J, Fin 3 ⊕ ρ a) → EV (D + 2)) (e : Fin (D + 1) ⊕ (Σ a : J, Fin 3 ⊕ ρ a)) : EV (D + 2) := p e + cc ax p e • hz D

/-- the table of a list of forms -/
noncomputable def tt (ax : J → Fin (D + 1)) (q : J → Fin D → Fin (D + 1)) (p : Fin (D + 1) ⊕ (Σ a : J, Fin 3 ⊕ ρ a) → EV (D + 2)) (a : J) (r : Fin 3 ⊕ ρ a) (i : Fin D) : ℝ :=
  -((gg ax p (.inr ⟨a, r⟩) ᵥ* iv (Fr p)) (q a i).castSucc / (gg ax p (.inr ⟨a, r⟩) ᵥ* iv (Fr p)) (Fin.last (D + 1)))

theorem cc_cont {p : Fin (D + 1) ⊕ (Σ a : J, Fin 3 ⊕ ρ a) → EV (D + 2)} (h : (Fr p).det ≠ 0) : ContinuousAt (cc ax) p := by
  rw [continuousAt_pi]
  rintro (m | ⟨a, r⟩)
  · exact continuousAt_const
  · have c := iv_cont Fr_cont h
    have c' : ∀ i j, ContinuousAt (fun p => iv (Fr p) i j) p := fun i j => continuousAt_pi.1 (continuousAt_pi.1 c i) j
    simp only [cc, dotProduct]
    refine ContinuousAt.neg (s5 fun i => ContinuousAt.mul ?_ (c' i _))
    exact ((continuous_apply i).comp (continuous_apply _)).continuousAt

theorem gv_cont {p : Fin (D + 1) ⊕ (Σ a : J, Fin 3 ⊕ ρ a) → EV (D + 2)} (h : (Fr p).det ≠ 0) (e) (j : Fin (D + 2)) : ContinuousAt (fun p => (gg ax p e ᵥ* iv (Fr p)) j) p := by
  have c := iv_cont Fr_cont h
  have c' : ∀ i j, ContinuousAt (fun p => iv (Fr p) i j) p := fun i j => continuousAt_pi.1 (continuousAt_pi.1 c i) j
  show ContinuousAt (fun p => ∑ i, (p e i + cc ax p e * hz D i) * iv (Fr p) i j) p
  refine s5 fun i => ContinuousAt.mul (ContinuousAt.add ?_ (ContinuousAt.mul ?_ continuousAt_const)) (c' i _)
  · exact ((continuous_apply i).comp (continuous_apply e)).continuousAt
  · exact (continuousAt_pi.1 (cc_cont h)) e

theorem cc_LS (Q : QPJ ax q) (τ : (a : J) → (Fin 3 ⊕ ρ a) → Fin D → ℝ) : cc ax (LSD q τ) = 0 := by
  funext e
  rcases e with m | ⟨a, r⟩
  · rfl
  · show -(_ ⬝ᵥ _) = (0 : ℝ)
    rw [Fr_LS, iv_one, neg_eq_zero]
    have : (fun i => (1 : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ) i (ax a).castSucc) = Pi.single (ax a).castSucc 1 := by funext i; rw [Matrix.one_apply, Pi.single_apply]
    rw [this, dotProduct_single, mul_one, LSD_a Q]

theorem gv_LS (Q : QPJ ax q) (τ : (a : J) → (Fin 3 ⊕ ρ a) → Fin D → ℝ) (e) : gg ax (LSD q τ) e ᵥ* iv (Fr (LSD q τ)) = LSD q τ e := by
  rw [Fr_LS, iv_one, Matrix.vecMul_one, gg, cc_LS Q]; simp

/-- one corner -/
theorem good_oneD (hD : 2 ≤ D) (DH : FamHostG True (D + 2)) (Q : QPJ ax q) {τ0 : (a : J) → (Fin 3 ⊕ ρ a) → Fin D → ℝ} (h0 : ∀ᶠ τ in 𝓝 τ0, ∀ a, TabR δ (τ a)) : ∃ᶠ τ in 𝓝 τ0, FGoodStarG True (hz D) (LSD q τ) := by
  set p0 := LSD q τ0 with hp0
  have d0 : (Fr p0).det ≠ 0 := by rw [hp0, Fr_LS, Matrix.det_one]; exact one_ne_zero
  have dn : ∀ᶠ p in 𝓝 p0, (Fr p).det ≠ 0 := Fr_cont.matrix_det.continuousAt.eventually_ne d0
  have H := DH (Fin (D + 1) ⊕ (Σ a : J, Fin 3 ⊕ ρ a)) (hz D) p0 (cc ax) (dn.mono fun p hp => cc_cont hp) (by
    have : (fun e => p0 e + cc ax p0 e • (hz D)) = LSD q τ0 := by funext e; rw [hp0, cc_LS Q]; simp
    rw [this]; exact star_LSD Q hD h0.self_of_nhds)
  have t0 : tt ax q p0 = τ0 := by
    funext a r i; show -(_ / _) = _; rw [hp0, gv_LS Q, LSD_q Q, LSD_4]; ring
  have tc : ContinuousAt (tt ax q) p0 := by
    refine continuousAt_pi.2 fun a => continuousAt_pi.2 fun r => continuousAt_pi.2 fun i => ?_
    refine ((gv_cont d0 _ _).div (gv_cont d0 _ _) ?_).neg
    rw [hp0, gv_LS Q, LSD_4]; norm_num
  have n4 : ∀ᶠ p in 𝓝 p0, ∀ a r, (gg ax p (.inr ⟨a, r⟩) ᵥ* iv (Fr p)) (Fin.last (D + 1)) < 0 := by
    rw [eventually_all]; intro a; rw [eventually_all]; intro r
    exact (gv_cont d0 _ _).eventually_lt continuousAt_const (by rw [hp0, gv_LS Q, LSD_4]; norm_num)
  rw [frequently_iff]
  intro U hU
  rw [← t0] at hU h0
  have W := (tc.eventually hU).and ((tc.eventually h0).and (dn.and n4))
  obtain ⟨W', hW, oW, mW⟩ := mem_nhds_iff.1 W
  obtain ⟨p1, h1, h2⟩ := mem_closure_iff.1 H W' oW mW
  obtain ⟨p, ⟨h3, h4⟩, ra⟩ := rat_denseQ.inter_open_nonempty _ (oW.inter isOpen_interior) ⟨p1, h1, h2⟩
  obtain ⟨a1, a2, a3, a4⟩ := hW h3
  have G : FGoodStarG True (hz D) (gg ax p) := interior_subset h4
  refine ⟨tt ax q p, a1, ?_⟩
  -- the frame
  have hzr : ∀ i, (hz D) i ∈ RQ := fun i => by
    refine Fin.lastCases ?_ (fun m => ?_) i
    · rw [hz_l]; exact neg_mem (by exact_mod_cast rq_rat 40)
    · rw [hz_c]; exact one_mem _
  have Fa : ∀ i j, Fr p i j ∈ RQ := fun i j => by
    refine Fin.lastCases ?_ (fun m => ?_) i
    · rw [show Fr p (Fin.last (D + 1)) = _ from Fr_4 p]
      simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
      exact mul_mem (by have := rq_rat (1 / 40); push_cast at this; exact this) (sub_mem (sum_mem fun m _ => ra _ _) (hzr j))
    · rw [Fr_c]; exact ra _ _
  have iva := su_iv RQ Fa
  have ca : ∀ e, cc ax p e ∈ RQ := by
    rintro (m | ⟨a, r⟩)
    · exact zero_mem _
    · exact neg_mem (su_dot (ra _) fun i => iva _ _)
  have ga : ∀ e j, (gg ax p e ᵥ* iv (Fr p)) j ∈ RQ := fun e j => su_dot (fun i => add_mem (ra e i) (mul_mem (ca e) (hzr i))) fun i => iva _ _
  have hd : (hz D) ᵥ* iv (Fr p) = (hz D) := by
    conv_lhs => rw [← Fr_hz p]
    rw [Matrix.vecMul_vecMul, mul_iv a3, Matrix.vecMul_one]
  have g0 : ∀ a r, (gg ax p (.inr ⟨a, r⟩) ᵥ* iv (Fr p)) (ax a).castSucc = 0 := fun a r => by
    rw [gg, Matrix.add_vecMul, Matrix.smul_vecMul, hd]
    show (p (.inr ⟨a, r⟩) ᵥ* iv (Fr p)) (ax a).castSucc + cc ax p (.inr ⟨a, r⟩) * (hz D) (ax a).castSucc = 0
    have : (hz D) (ax a).castSucc = 1 := hz_c _
    rw [this, mul_one]
    show _ + -(_ ⬝ᵥ _) = 0
    exact add_neg_cancel _
  refine fgood_trG G (star_LSD Q hD a2) a3 Fa (b := fun e => match e with | .inl _ => 1 | .inr ⟨a, r⟩ => -(gg ax p (.inr ⟨a, r⟩) ᵥ* iv (Fr p)) (Fin.last (D + 1))) ?_ ?_ (Fr_hz p) ?_
  · rintro (m | ⟨a, r⟩)
    · exact one_pos
    · exact neg_pos.2 (a4 a r)
  · rintro (m | ⟨a, r⟩)
    · exact one_mem _
    · exact neg_mem (ga _ _)
  · rintro (m | ⟨a, r⟩)
    · show (1 : ℝ) • ((Pi.single m.castSucc 1 : EV (D + 2)) ᵥ* Fr p) = p (.inl m) + (0 : ℝ) • (hz D)
      rw [one_smul, zero_smul, add_zero, Matrix.single_one_vecMul, Matrix.row]
      exact Fr_c p m
    · show (-(gg ax p (.inr ⟨a, r⟩) ᵥ* iv (Fr p)) (Fin.last (D + 1))) • (LSD q (tt ax q p) (.inr ⟨a, r⟩) ᵥ* Fr p) = gg ax p (.inr ⟨a, r⟩)
      have ne := (a4 a r).ne
      have : (-(gg ax p (.inr ⟨a, r⟩) ᵥ* iv (Fr p)) (Fin.last (D + 1))) • LSD q (tt ax q p) (.inr ⟨a, r⟩) = gg ax p (.inr ⟨a, r⟩) ᵥ* iv (Fr p) := by
        funext j
        rw [Pi.smul_apply, smul_eq_mul]
        refine Fin.lastCases ?_ (fun m => ?_) j
        · rw [show LSD q (tt ax q p) (.inr ⟨a, r⟩) (Fin.last (D + 1)) = -1 from LSD_4 _ a r]; simp
        · rcases Q.cases a m with rfl | ⟨i, rfl⟩
          · rw [LSD_a Q, g0, mul_zero]
          · rw [LSD_q Q, tt]; field_simp
      rw [← Matrix.smul_vecMul, this, Matrix.vecMul_vecMul, iv_mul a3, Matrix.vecMul_one]

section cst

variable {L A : Type} {μ : L → Type} {ed : A → L}

/-- a table of the edge number a as a table of the edge l = ed a -/
def cst (τ : (a : A) → (Fin 3 ⊕ μ (ed a)) → Fin D → ℝ) {l : L} {a : A} (h : ed a = l) : (Fin 3 ⊕ μ l) → Fin D → ℝ := h ▸ τ a

theorem cst_ed (ei : Function.Injective ed) (τ : (a : A) → (Fin 3 ⊕ μ (ed a)) → Fin D → ℝ) {a a' : A} (h : ed a' = ed a) : cst τ h = τ a := by
  obtain rfl := ei h; rfl

theorem cst_T (T : (l : L) → (Fin 3 ⊕ μ l) → Fin D → ℝ) {l : L} {a : A} (h : ed a = l) : cst (fun a => T (ed a)) h = T l := by subst h; rfl

theorem cst_cont {l : L} {a : A} (h : ed a = l) : Continuous fun τ : (a : A) → (Fin 3 ⊕ μ (ed a)) → Fin D → ℝ => cst τ h := by subst h; exact continuous_apply a

end cst

/-- all corners -/
theorem goodTablesD (hD : 2 ≤ D) (DH : FamHostG True (D + 2)) {G L : Type} (μ : L → Type) [∀ l, Fintype (μ l)] [Finite G] [Finite L] (J : G → Type) [∀ v, Fintype (J v)] (ax : ∀ v, J v → Fin (D + 1)) (q : ∀ v, J v → Fin D → Fin (D + 1)) (ed : ∀ v, J v → L)
    (Q : ∀ v, QPJ (ax v) (q v)) (ei : ∀ v, Function.Injective (ed v)) (δ : ℝ) (α0 : (l : L) → (Fin 3 ⊕ μ l) → Fin D → ℝ) (hα : ∀ᶠ T in 𝓝 α0, ∀ l, TabR δ (T l)) (W) (hW : W ∈ 𝓝 α0) :
    ∃ T ∈ W, (∀ l r i, T l r i ∈ RQ) ∧ (∀ v, Star (hz D) (LSD (q v) fun a => T (ed v a))) ∧ ∀ v, FGoodStarG True (hz D) (LSD (q v) fun a => T (ed v a)) := by
  classical
  have := Fintype.ofFinite G
  -- being good is open
  have op : ∀ {T : (l : L) → (Fin 3 ⊕ μ l) → Fin D → ℝ}, (∀ᶠ T' in 𝓝 T, ∀ l, TabR δ (T' l)) → ∀ v, FGoodStarG True (hz D) (LSD (q v) fun a => T (ed v a)) → ∀ᶠ T' in 𝓝 T, FGoodStarG True (hz D) (LSD (q v) fun a => T' (ed v a)) := fun {T} h v g => by
    have c : Continuous fun T' : (l : L) → (Fin 3 ⊕ μ l) → Fin D → ℝ => LSD (q v) fun a => T' (ed v a) := LSD_cont.comp (by fun_prop)
    filter_upwards [c.continuousAt.eventually (fgood_openG g), h] with T' h1 h2
    exact h1 (star_LSD (Q v) hD fun a => h2 _)
  have main : ∀ (F : Finset G) (T0 : (l : L) → (Fin 3 ⊕ μ l) → Fin D → ℝ), (∀ᶠ T in 𝓝 T0, ∀ l, TabR δ (T l)) → ∃ᶠ T in 𝓝 T0, ∀ v ∈ F, FGoodStarG True (hz D) (LSD (q v) fun a => T (ed v a)) := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro T0 _; exact Eventually.frequently (Eventually.of_forall fun T v hv => absurd hv (Finset.notMem_empty v))
    | insert v F _ ih =>
      intro T0 h0
      rw [frequently_iff]
      intro U hU
      obtain ⟨T1, h1, h2, h3⟩ := ((ih T0 h0).and_eventually ((eventually_eventually_nhds.2 hU).and (eventually_eventually_nhds.2 h0))).exists
      let Φ : ((a : J v) → (Fin 3 ⊕ μ (ed v a)) → Fin D → ℝ) → (l : L) → (Fin 3 ⊕ μ l) → Fin D → ℝ := fun τ l => if h : ∃ a, ed v a = l then cst τ h.choose_spec else T1 l
      have Φv : ∀ τ a, Φ τ (ed v a) = τ a := fun τ a => by
        have h : ∃ a', ed v a' = ed v a := ⟨a, rfl⟩
        simp only [Φ]; rw [dite_eq_left h]; exact cst_ed (ei v) τ _
      have Φ1 : Φ (fun a => T1 (ed v a)) = T1 := by
        funext l; simp only [Φ]; split_ifs with h
        · exact cst_T T1 _
        · rfl
      have Φc : Continuous Φ := by
        refine continuous_pi fun l => ?_
        simp only [Φ]; split_ifs with h
        · exact cst_cont _
        · exact continuous_const
      have e1 : ∀ᶠ T in 𝓝 T1, ((∀ w ∈ F, FGoodStarG True (hz D) (LSD (q w) fun a => T (ed w a))) ∧ T ∈ U) ∧ ∀ l, TabR δ (T l) := by
        refine (Eventually.and ?_ h2).and h3
        rw [eventually_all_finset]; exact fun w hw => op h3 w (h1 w hw)
      rw [← Φ1] at e1
      have e2 := (Φc.continuousAt (x := fun a => T1 (ed v a))).eventually e1
      have g1 := good_oneD hD DH (Q v) (τ0 := fun a => T1 (ed v a)) (e2.mono fun τ h a => by have := h.2 (ed v a); rwa [Φv] at this)
      obtain ⟨τ, t1, ⟨t2, t3⟩, -⟩ := (g1.and_eventually e2).exists
      refine ⟨Φ τ, t3, fun w hw => ?_⟩
      rcases Finset.mem_insert.1 hw with rfl | hw
      · simp only [Φv]; exact t1
      · exact t2 w hw
  obtain ⟨T1, g1, h1, h1'⟩ := ((main Finset.univ α0 hα).and_eventually ((eventually_eventually_nhds.2 hα).and (eventually_eventually_nhds.2 hW))).exists
  have e1 : ∀ᶠ T in 𝓝 T1, (∀ v, FGoodStarG True (hz D) (LSD (q v) fun a => T (ed v a))) ∧ T ∈ W ∧ ∀ l, TabR δ (T l) := by
    refine Eventually.and ?_ (Eventually.and h1' h1)
    rw [eventually_all]; exact fun v => op h1 v (g1 v (Finset.mem_univ v))
  obtain ⟨V, hV, oV, mV⟩ := mem_nhds_iff.1 e1
  have dn : Dense {T : (l : L) → (Fin 3 ⊕ μ l) → Fin D → ℝ | ∀ l r s, T l r s ∈ RQ} := by
    refine Dense.mono ?_ (dense_pi Set.univ fun (_ : L) _ => rat_denseQ)
    intro p hp i; exact hp i trivial
  obtain ⟨T, h2, h3⟩ := dn.inter_open_nonempty V oV ⟨T1, mV⟩
  exact ⟨T, (hV h2).2.1, h3, fun v => star_LSD (Q v) hD fun a => (hV h2).2.2 _, (hV h2).1⟩

end PL.N2.St
