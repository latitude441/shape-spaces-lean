/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyEveryType.Windef
public import Library.FacetEveryType.Thin

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
FROM THE THIN FAMILY TO A FULL NEIGHBOURHOOD, FOR THE RATIONAL WINDOW.

Notes on the statements. No cited theorem.

=== STATEMENTS
* thin : Consider lists of planes P and the thin family P = P' + c(P') tau. If near one point the independent subsets of the vectors of the rational window do not change on the thin family, then for ALL P near this point the zero vectors of each extreme form of the window at the point lie in a hyperplane (`thin`).
-/

/-! # Facet family every type: thin

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module Matrix PT4.Arith PT4.Per Filter Topology

namespace PT4.Fm

open PT4.Fv (E5)

open PT4.Fk (dv dv_dot vd vd_apply)

open PT4.Fb

open PT4.Pb

theorem thin {I V : Type} [Finite I] [Finite V] {m : ℕ} [NeZero (7 * m + 2)] {K γ : ℝ} {u z : Fin m → ℝ} {q : Fin m → Option (V ⊕ I)} (Pn : Pn4 K γ u z q)
    {wf : (I → E5) → V → Fin 4 → ℝ} {c : (I → E5) → I → ℝ} {P1' P1 : I → E5} {G1 : I → Fin 3 → ℝ} (hP1 : thn c P1' = P1)
    (wmod : ∀ (P : I → E5) (d : I → ℝ), wf (fun e => P e + d e • tauv) = wf P) (hw : ContinuousAt wf P1) (hc : ContinuousAt c P1')
    (good : Good4 u z q (cfg (wf P1) P1 G1)) (pos : ∀ e, 0 < P1 e 0) (slo : ∀ e j, u j - P1 e 1 / P1 e 0 ≠ 0)
    (core : ∀ e v, ¬ IsW v → 0 < P1 e ⬝ᵥ x4 K u z q (cfg (wf P1) P1 G1) v)
    (wn : ∀ e f, 0 ≤ P1 e ⬝ᵥ Wv4 (wf P1 f)) (gn : ∀ e e', e' ≠ e → 0 < P1 e ⬝ᵥ Wv4 (geo (P1 e') (G1 e'))) (ex : ∀ e, ∃ f, P1 e ⬝ᵥ Wv4 (wf P1 f) = 0)
    (per : ∀ᶠ P in 𝓝 P1, ∀ e f, P1 e ⬝ᵥ Wv4 (wf P1 f) = 0 → P e ⬝ᵥ Wv4 (wf P f) = 0)
    (apart : ∀ n : E5, n ≠ 0 → (∀ v, 0 ≤ n ⬝ᵥ x4 K u z q (cfg (wf P1) P1 G1) v) → ∀ e e', n ⬝ᵥ Wv4 (geo (P1 e) (G1 e)) = 0 → n ⬝ᵥ Wv4 (geo (P1 e') (G1 e')) = 0 → e = e')
    (mat : ∀ᶠ x : (I → E5) × (I → Fin 3 → ℝ) in 𝓝 (P1', G1), ∀ A : Set (Nm m (V ⊕ I)),
      LinearIndependent ℝ (fun a : A => x4 K u z q (cfg (wf (thn c x.1)) (thn c x.1) x.2) a) ↔ LinearIndependent ℝ (fun a : A => x4 K u z q (cfg (wf P1) P1 G1) a)) :
    ∀ᶠ P in 𝓝 P1, ∀ n, Extr (x4 K u z q (cfg (wf P1) P1 G1)) n → ∃ n' : E5, n' ≠ 0 ∧ ∀ v, n ⬝ᵥ x4 K u z q (cfg (wf P1) P1 G1) v = 0 → n' ⬝ᵥ x4 K u z q (cfg (wf P) P G1) v = 0 := by
  classical
  set x1 := x4 K u z q (cfg (wf P1) P1 G1) with hx1
  suffices H : ∀ A : Set (Nm m (V ⊕ I)), ∀ᶠ P in 𝓝 P1, (∃ n, Extr x1 n ∧ A = {v | n ⬝ᵥ x1 v = 0}) → ∃ n' : E5, n' ≠ 0 ∧ ∀ v ∈ A, n' ⬝ᵥ x4 K u z q (cfg (wf P) P G1) v = 0 by
    filter_upwards [eventually_all.2 H] with P h n hn
    exact h _ ⟨n, hn, rfl⟩
  intro A
  by_cases k : ∃ n, Extr x1 n ∧ A = {v | n ⬝ᵥ x1 v = 0}
  swap; · exact Eventually.of_forall fun P h => absurd h k
  obtain ⟨n, ⟨n0, nn, nx⟩, hA⟩ := k
  refine Eventually.mono ?_ fun P h _ => h
  have memA : ∀ v, v ∈ A ↔ n ⬝ᵥ x1 v = 0 := fun v => by rw [hA]; rfl
  obtain ⟨k, p, r, k0, hp, hr, ev⟩ := x4_ne Pn good n0 nn
  obtain ⟨j0, hj0⟩ := loc1 Pn good hp hr
  have hj0 : ∀ v, ¬ IsW v → v ∈ A → ∀ g' g'' : V ⊕ I → Fin 4 → ℝ, (∀ o, q j0 = some o → gm4 (g' o) (u j0) (z j0) = gm4 (g'' o) (u j0) (z j0)) → x4 K u z q g' v = x4 K u z q g'' v := fun v hv ha =>
    hj0 v hv ((mul_eq_zero.1 ((ev _).symm.trans ((memA v).1 ha))).resolve_left k0.ne')
  let gn' : I → Nm m (V ⊕ I) := fun e => .inr (.inr (.inr (.inr e)))
  -- the member of the thin family
  let Q : (I → E5) → I → E5 := fun P e => P e + (-c P1' e) • tauv
  let R : (I → E5) → I → E5 := fun P => thn c (Q P)
  let S : (I → E5) → I → Fin 3 → ℝ := fun P e => if q j0 = some (.inr e) then shift (R P e) (u j0) (z j0) (G1 e) (gm4 (geo (P e) (G1 e)) (u j0) (z j0)) else G1 e
  have Q1 : Q P1 = P1' := by
    funext e; show P1 e + _ = _
    rw [← hP1]; show P1' e + c P1' e • tauv + _ = _
    rw [neg_smul, add_neg_cancel_right]
  have R1 : R P1 = P1 := by show thn c (Q P1) = P1; rw [Q1, hP1]
  have S1 : S P1 = G1 := by
    funext e
    show (if _ then _ else _) = _
    split_ifs
    · rw [R1, shift_self]
    · rfl
  have cQ : ContinuousAt Q P1 := by
    have : Continuous Q := by show Continuous fun (P : I → E5) e => P e + (-c P1' e) • tauv; fun_prop
    exact this.continuousAt
  have cR : ContinuousAt R P1 := by
    have h1 : ContinuousAt (fun P => c (Q P)) P1 := ContinuousAt.comp (g := c) (by rw [Q1]; exact hc) cQ
    refine continuousAt_pi.2 fun e => ?_
    exact ((continuousAt_pi.1 cQ) e).add (((continuousAt_pi.1 h1) e).smul continuousAt_const)
  have cS : ContinuousAt S P1 := by
    refine continuousAt_pi.2 fun e => ?_
    show ContinuousAt (fun P => if q j0 = some (.inr e) then shift (R P e) (u j0) (z j0) (G1 e) (gm4 (geo (P e) (G1 e)) (u j0) (z j0)) else G1 e) P1
    split_ifs
    · have ce : ContinuousAt (fun P : I → E5 => P e) P1 := (continuous_apply e).continuousAt
      refine shift_cont ((continuousAt_pi.1 cR) e) (gm4_at (geo_cont ce continuousAt_const (pos e).ne') _ _) ?_ ?_ _
      · rw [R1]; exact (pos e).ne'
      · rw [R1]; exact slo e j0
    · exact continuousAt_const
  have wR : ∀ P, wf (R P) = wf P := fun P => by
    have : R P = fun e => P e + (-c P1' e + c (Q P) e) • tauv := by
      funext e; show P e + (-c P1' e) • tauv + c (Q P) e • tauv = _
      rw [add_smul, add_assoc]
    rw [this, wmod]
  have evm : ∀ᶠ P in 𝓝 P1, ∀ A : Set (Nm m (V ⊕ I)), LinearIndependent ℝ (fun a : A => x4 K u z q (cfg (wf (R P)) (R P) (S P)) a) ↔ LinearIndependent ℝ (fun a : A => x1 a) := by
    have t : Tendsto (fun P => (Q P, S P)) (𝓝 P1) (𝓝 (P1', G1)) := by
      have := cQ.prodMk cS
      unfold ContinuousAt at this
      simp only [Q1, S1] at this
      exact this
    exact t.eventually mat
  have evR : ∀ᶠ P in 𝓝 P1, ∀ e, R P e 0 ≠ 0 ∧ u j0 - R P e 1 / R P e 0 ≠ 0 := eventually_all.2 fun e => by
    have a0 := (continuousAt_pi.1 ((continuousAt_pi.1 cR) e)) 0
    have a1 := (continuousAt_pi.1 ((continuousAt_pi.1 cR) e)) 1
    have h0 : R P1 e 0 ≠ 0 := by rw [R1]; exact (pos e).ne'
    refine (a0.eventually (isOpen_ne.mem_nhds h0)).and ((continuousAt_const.sub (a1.div a0 h0)).eventually (isOpen_ne.mem_nhds ?_))
    show u j0 - R P1 e 1 / R P1 e 0 ≠ 0
    rw [R1]; exact slo e j0
  -- the lists agree without the further vectors
  have agree : ∀ᶠ P in 𝓝 P1, ∀ v ∈ A, (∀ e, v ≠ gn' e) → x4 K u z q (cfg (wf P) P G1) v = x4 K u z q (cfg (wf (R P)) (R P) (S P)) v := by
    filter_upwards [evR] with P hR v hv ne
    by_cases cv : IsW v
    · rcases v with t | r | k | f | e
      · exact cv.elim
      · exact cv.elim
      · exact cv.elim
      · show Wv4 (wf P f) = Wv4 (wf (R P) f); rw [wR]
      · exact absurd rfl (ne e)
    · refine hj0 v cv hv _ _ fun o ho => ?_
      rcases o with f | e
      · show gm4 (wf P f) _ _ = gm4 (wf (R P) f) _ _; rw [wR]
      · show gm4 (geo (P e) (G1 e)) _ _ = gm4 (geo (R P e) (S P e)) _ _
        have : S P e = shift (R P e) (u j0) (z j0) (G1 e) (gm4 (geo (P e) (G1 e)) (u j0) (z j0)) := ite_eq_left ho
        rw [this, shift_spec (hR e).1 (hR e).2]
  have rkA := rk_of_kill n0 fun a ha => (memA a).1 ha
  by_cases hg : ∃ e, gn' e ∈ A
  swap
  · -- no further vector
    push Not at hg
    filter_upwards [evm, agree] with P h1 h2
    refine kill ?_
    rw [Set.image_congr fun v hv => h2 v hv fun e he => hg e (he ▸ hv), rk_eq h1]
    exact rkA
  obtain ⟨e, he⟩ := hg
  have he0 : n ⬝ᵥ Wv4 (geo (P1 e) (G1 e)) = 0 := (memA _).1 he
  obtain ⟨A1, hA1⟩ : ∃ A1, A1 = A \ {gn' e} := ⟨_, rfl⟩
  have sub1 : A1 ⊆ A := by rw [hA1]; exact Set.diff_subset
  have ins : A = insert (gn' e) A1 := by rw [hA1, Set.insert_diff_singleton, Set.insert_eq_of_mem he]
  have no1 : ∀ v ∈ A1, ∀ e', v ≠ gn' e' := fun v hv e' h => by
    have a : gn' e' ∈ A := h ▸ sub1 hv
    have := apart n n0 nn e e' he0 ((memA _).1 a)
    subst this
    rw [hA1] at hv; exact hv.2 h
  by_cases rk : finrank ℝ (Submodule.span ℝ (x1 '' A1)) ≤ 3
  · filter_upwards [evm, agree] with P h1 h2
    refine kill ?_
    rw [ins]
    refine (rk_insert _ _ _).trans ?_
    rw [Set.image_congr fun v hv => h2 v (sub1 hv) (no1 v hv), rk_eq h1]
    omega
  -- a pin of e that keeps the seen height
  obtain ⟨j, hj, jj⟩ : ∃ j, q j = some (.inr e) ∧ (q j0 = some (.inr e) → j = j0) := by
    by_cases k : q j0 = some (.inr e)
    · exact ⟨j0, k, fun _ => rfl⟩
    · obtain ⟨j, h, -⟩ := Pn.four (.inr e); exact ⟨j 0, h 0, fun h => absurd h k⟩
  have r0 := (pos e).ne'
  have move : ∀ D : Fin 3 → ℝ, (∀ s : ℝ, gm4 (geo (P1 e) (G1 e + s • D)) (u j) (z j) = gm4 (geo (P1 e) (G1 e)) (u j) (z j)) → n ⬝ᵥ (Wv4 (geo (P1 e) (G1 e + D)) - Wv4 (geo (P1 e) (G1 e))) = 0 := by
    intro D hD
    let Gs : ℝ → I → Fin 3 → ℝ := fun s => Function.update G1 e (G1 e + s • D)
    have cG : Continuous Gs := continuous_const.update e (by fun_prop)
    have t : Tendsto (fun s => (P1', Gs s)) (𝓝[≠] (0 : ℝ)) (𝓝 (P1', G1)) := by
      have := (continuous_const (y := P1')).prodMk cG
      have := this.tendsto 0
      have g0 : Gs 0 = G1 := by simp [Gs]
      rw [g0] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨s, hs, s0⟩ := ((t.eventually mat).and self_mem_nhdsWithin).exists
    have s0 : s ≠ 0 := s0
    simp only [hP1] at hs
    set xs := x4 K u z q (cfg (wf P1) P1 (Gs s)) with hxs
    have same : ∀ v ∈ A1, xs v = x1 v := fun v hv => by
      by_cases cv : IsW v
      · rcases v with t | r | k | f | e'
        · exact cv.elim
        · exact cv.elim
        · exact cv.elim
        · rfl
        · exact absurd rfl (no1 _ hv e')
      · refine hj0 v cv (sub1 hv) _ _ fun o ho => ?_
        rcases o with f | e'
        · rfl
        · show gm4 (geo (P1 e') (Gs s e')) _ _ = gm4 (geo (P1 e') (G1 e')) _ _
          by_cases ee : e' = e
          · subst ee
            have : Gs s e' = G1 e' + s • D := Function.update_self ..
            rw [this, ← jj ho, hD]
          · have : Gs s e' = G1 e' := Function.update_of_ne ee ..
            rw [this]
    have i1 : xs '' A1 = x1 '' A1 := Set.image_congr same
    have le : Submodule.span ℝ (x1 '' A1) ≤ Submodule.span ℝ (xs '' A) := by rw [← i1]; exact Submodule.span_mono (Set.image_mono sub1)
    have eq := Submodule.eq_of_le_of_finrank_le le (by rw [rk_eq hs A]; omega)
    have mem : xs (gn' e) ∈ Submodule.span ℝ (x1 '' A1) := by rw [eq]; exact Submodule.subset_span ⟨_, he, rfl⟩
    have kl : Submodule.span ℝ (x1 '' A1) ≤ LinearMap.ker (vd n) := Submodule.span_le.2 (by rintro _ ⟨a, ha, rfl⟩; exact (memA a).1 (sub1 ha))
    have z1 : n ⬝ᵥ xs (gn' e) = 0 := kl mem
    have z2 : n ⬝ᵥ Wv4 (geo (P1 e) (G1 e + s • D)) = 0 := by
      have : xs (gn' e) = Wv4 (geo (P1 e) (Gs s e)) := rfl
      rw [this, show Gs s e = G1 e + s • D from Function.update_self ..] at z1; exact z1
    have := geo_aff n (P1 e) (G1 e) D s
    rw [z2, he0, sub_zero, eq_comm, mul_eq_zero, or_iff_right s0] at this
    rw [dotProduct_sub, he0]; exact this
  have tab := pin_tab Pn good j
  set pin := pnv (u j) (z j) (Z4 u z q (cfg (wf P1) P1 G1) j) with hpin
  have pin1 : pin 0 = 1 := rfl
  obtain ⟨al, be, hn⟩ := two_forms r0 (slo e j) (G1 e) ((tab (gn' e)).2.2 hj) he0
    (move _ (hgt1 r0 (slo e j) (G1 e))) (move _ (hgt2 r0 (slo e j) (G1 e)))
  have val : ∀ v, n ⬝ᵥ v = al * (P1 e ⬝ᵥ v) + be * (pin ⬝ᵥ v) := fun v => by rw [hn, add_dotProduct, smul_dotProduct, smul_dotProduct]; rfl
  let vc : Nm m (V ⊕ I) := .inr (.inr (.inl (j, true)))
  have vc0 : pin ⬝ᵥ x1 vc = 0 := (tab vc).2.2 rfl
  have vc1 : 0 < P1 e ⬝ᵥ x1 vc := core e vc fun h => h
  have al0 : 0 ≤ al := by
    have := nn vc; rw [val, vc0, mul_zero, add_zero] at this
    exact nonneg_of_mul_nonneg_left this vc1
  have be0 : 0 ≤ be := by
    obtain ⟨f, hf⟩ := ex e
    let vf : Nm m (V ⊕ I) := .inr (.inr (.inr (.inl f)))
    have a : P1 e ⬝ᵥ x1 vf = 0 := hf
    have b : 0 < pin ⬝ᵥ x1 vf := lt_of_le_of_ne (tab vf).1 fun h => by
      have : q j = some (.inl f) := (tab vf).2.1 h.symm
      rw [hj] at this; simp at this
    have := nn vf; rw [val, a, mul_zero, zero_add] at this
    exact nonneg_of_mul_nonneg_left this b
  have Pnn : ∀ v, 0 ≤ P1 e ⬝ᵥ x1 v := fun v => by
    by_cases cv : IsW v
    · rcases v with t | r | k | f | e'
      · exact cv.elim
      · exact cv.elim
      · exact cv.elim
      · exact wn e f
      · by_cases ee : e' = e
        · subst ee; exact (geo_zero r0 (G1 e')).ge
        · exact (gn e e' ee).le
    · exact (core e v cv).le
  have evg : ∀ᶠ P in 𝓝 P1, Good4 u z q (cfg (wf P) P G1) ∧ P e 0 ≠ 0 := by
    have cc : ContinuousAt (fun P => cfg (wf P) P G1) P1 := continuousAt_pi.2 fun o => by
      rcases o with f | e'
      · exact (continuousAt_pi.1 hw) f
      · have ce : ContinuousAt (fun P : I → E5 => P e') P1 := (continuous_apply e').continuousAt
        exact geo_cont ce continuousAt_const (pos e').ne'
    refine (cc.eventually (good4_open good)).and ?_
    exact ((continuous_apply_apply e 0).continuousAt).eventually (isOpen_ne.mem_nhds r0)
  rcases al0.eq_or_lt with a0 | a0
  · -- the pin
    have b0 : be ≠ 0 := by rintro rfl; exact n0 (by rw [hn, ← a0]; simp)
    filter_upwards [evg] with P hP
    refine ⟨pnv (u j) (z j) (Z4 u z q (cfg (wf P) P G1) j), fun h => by have := congrFun h 0; simp [pnv] at this, fun v hv => ?_⟩
    refine (pin_tab Pn hP.1 j v).2.2 ((tab v).2.1 ?_)
    have := (memA v).1 hv
    rw [val, ← a0, zero_mul, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_left b0
  rcases be0.eq_or_lt with b0 | b0
  · -- the plane
    filter_upwards [evg, per] with P hP hper
    refine ⟨P e, fun h => hP.2 (by rw [h]; rfl), fun v hv => ?_⟩
    have z0 : P1 e ⬝ᵥ x1 v = 0 := by
      have := (memA v).1 hv
      rw [val, ← b0, zero_mul, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left a0.ne'
    by_cases cv : IsW v
    · rcases v with t | r | k | f | e'
      · exact cv.elim
      · exact cv.elim
      · exact cv.elim
      · exact hper e f z0
      · by_cases ee : e' = e
        · subst ee; exact geo_zero hP.2 (G1 e')
        · exact absurd z0 (gn e e' ee).ne'
    · exact absurd z0 (core e v cv).ne'
  · exfalso
    obtain ⟨d, hd⟩ := nx pin fun v hv => by
      rw [val] at hv
      have h1 := mul_nonneg a0.le (Pnn v)
      have h2 := mul_nonneg b0.le (tab v).1
      have := (add_eq_zero_iff_of_nonneg h1 h2).1 hv
      exact (mul_eq_zero.1 this.2).resolve_left b0.ne'
    have e1 : pin ⬝ᵥ x1 vc = d * (n ⬝ᵥ x1 vc) := by rw [hd, smul_dotProduct]; rfl
    rw [vc0, val, vc0, mul_zero, add_zero, eq_comm, mul_eq_zero] at e1
    have d0 : d = 0 := e1.resolve_right (mul_pos a0 vc1).ne'
    rw [hd, d0, zero_smul] at pin1
    simp at pin1

end PT4.Fm
