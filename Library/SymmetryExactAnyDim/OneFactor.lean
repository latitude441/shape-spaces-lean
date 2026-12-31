/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.FormNumbers

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
A linear map that permutes the vertex rays of two hosts in R^(r+5) is one factor on the base space R^5.
Clause (e) and the Corollary, Theorem B and Theorem C of these texts are not in this unit.

Notes on the statements. `Lst` is the list of the facts on a host that are used: the base vectors, the vectors (0, e_j) and (1, -e_j), the valid cells of the last column with each S, four more valid cells with S empty, and one positive form. The hosts have them. No cited theorem.

=== STATEMENTS
* Lst : A linear map that permutes the vertex rays of two hosts in R^(r+5) is one factor on the base space R^5.
* kk : a form of this kind that is >= 0 on the list has its parameter in K
* kap : Each automorphism that takes columns to columns
-/

/-! # Symmetry exact any dim: one factor

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.Red PT4.Arith PT4.Nls PT4.Ng

open PT4.Cls (VV gv)

open PT4.Fw (gw)

open PT4.Dim (F5 FF)

open PT4.Dm (pnt)

namespace PT4.Syd.Rw

variable {r : ℕ} {ι W : Type} {N1 M1 c : ℕ} {X X' : Finset ℝ} {C C' : ι → Ell} {y y' : VV ι N1 M1 c ⊕ W → FF r}

/-- the parameter of a cell -/
noncomputable def vq (q : ℕ) (S : Finset (Fin r)) : VK r := ((q : ℝ), (q : ℝ) ^ 2, fun j => if j ∈ S then 1 else 0)

structure Lst (N1 M1 c : ℕ) (X : Finset ℝ) (C : ι → Ell) (y : VV ι N1 M1 c ⊕ W → FF r) : Prop where
  base : ∃ k : VV ι N1 M1 c → ℝ, ∀ v, 0 < k v ∧ y (.inl v) = (k v • gv N1 M1 c X C v, 0)
  pp : ∀ j, ∃ u, y u = (0, Pi.single j 1)
  qq : ∀ j, ∃ u, y u = (PT4.Dim.one, -Pi.single j 1)
  last : ∀ q : ℕ, q ≤ M1 + 100 → ∀ S u, 0 ≤ Fv ((N1 : ℝ) + 100) (vq q S) (y u)
  two : ∀ j : ℕ, j ≤ 1 → ∀ q : ℕ, (q = 0 ∨ q = M1 + 100) → ∀ u, 0 ≤ Fv ((N1 : ℝ) + j) (vq q ∅) (y u)
  pos : ∃ lam : FF r →ₗ[ℝ] ℝ, ∀ u, 0 < lam (y u)

/-- a form of this kind that is >= 0 on the list has its parameter in K -/
theorem Lst.kk (L : Lst N1 M1 c X C y) {p : ℝ} {v : VK r} (h : ∀ u, 0 ≤ Fv p v (y u)) : KK (M1 + 100) v := by
  obtain ⟨k, hk⟩ := L.base
  refine ⟨inb_rows fun ρ => ?_, fun j => ⟨?_, ?_⟩⟩
  · have a := h (.inl (.inr (.inl ρ)))
    rw [(hk _).2, show ((k (.inr (.inl ρ)) • gv N1 M1 c X C (.inr (.inl ρ)), 0) : FF r) = k (.inr (.inl ρ)) • (gv N1 M1 c X C (.inr (.inl ρ)), 0) by simp, Fv_smul] at a
    have a := nonneg_of_mul_nonneg_right a (hk _).1
    have e : Fv p v (gv N1 M1 c X C (.inr (.inl ρ)), 0) = side (mm M1) (fun k => (k : ℝ)) ρ.val 0 + side (mm M1) (fun k => (k : ℝ)) ρ.val 1 * v.1 + side (mm M1) (fun k => (k : ℝ)) ρ.val 2 * v.2.1 := by
      simp [Fv, ba, gv, PT4.Cls.gvec]; ring
    rwa [e] at a
  · obtain ⟨u, hu⟩ := L.pp j
    have a := h u; rw [hu] at a
    have e : Fv p v ((0 : F5), (Pi.single j 1 : Fin r → ℝ)) = v.2.2 j := Fv_es p v j
    rwa [e] at a
  · obtain ⟨u, hu⟩ := L.qq j
    have a := h u; rw [hu] at a
    have e : Fv p v (PT4.Dim.one, -(Pi.single j 1 : Fin r → ℝ)) = 1 - v.2.2 j := by
      simp [Fv, ba, PT4.Dim.one, Pi.single_apply]; ring
    rw [e] at a; linarith

theorem Lst.non (L : Lst N1 M1 c X C y) (hM : 86 ≤ M1) {v : VK r} (hv : KK (M1 + 100) v) (u) : 0 ≤ Fv ((N1 : ℝ) + 100) v (y u) :=
  Fv_nonneg (by omega) (fun q hq S => L.last q hq S u) hv

/-- each automorphism that takes columns to columns -/
theorem kap [Fintype ι] [Fintype W] (hM : 86 ≤ M1) (hA : Wk N1 X C) (hA' : Wk N1 X' C') (h : X.card = c) (h' : X'.card = c) (ne : X.Nonempty) (left : ∀ a ∈ X, 2 * a < (N1 : ℝ) + 100) (left' : ∀ a ∈ X', 2 * a < (N1 : ℝ) + 100)
    (L : Lst N1 M1 c X C y) (L' : Lst N1 M1 c X' C' y') (big : 3 * (9 * (M1 + 101) + Fintype.card ι + Fintype.card W + 5 * (4 * c + 2) + 3) + 1000 ≤ N1)
    (Ψ : FF r ≃ₗ[ℝ] FF r) (σ : VV ι N1 M1 c ⊕ W ≃ VV ι N1 M1 c ⊕ W) {l : VV ι N1 M1 c ⊕ W → ℝ} (hl : ∀ u, 0 < l u) (H : ∀ u, Ψ (y u) = l u • y' (σ u)) (hc : ∀ t, ∃ t', σ (.inl (.inl t)) = .inl (.inl t')) :
    X = X' ∧ ∃ κ : ℝ, 0 < κ ∧ (∀ e, Ψ (e, 0) = κ • (e, 0)) ∧ ∀ j, (Ψ (es j)).1 3 = 0 ∧ (Ψ (es j)).1 4 = 0 := by
  classical
  obtain ⟨k, hk⟩ := L.base
  obtain ⟨k', hk'⟩ := L'.base
  have cu := colu_c hA h
  -- (A)
  let Φ : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) := (LinearMap.fst ℝ F5 (Fin r → ℝ)).comp (Ψ.toLinearMap.comp (LinearMap.inl ℝ F5 (Fin r → ℝ)))
  let z' : W → Fin 5 → ℝ := fun w => (y' (.inr w)).1
  let m : VV ι N1 M1 c ⊕ W → ℝ := Sum.elim k' fun _ => 1
  have m0 : ∀ u, 0 < m u := by rintro (v | w); exacts [(hk' v).1, one_pos]
  have ym : ∀ u, (y' u).1 = m u • gw N1 M1 c X' C' z' u := by
    rintro (v | w)
    · rw [(hk' v).2]; rfl
    · show _ = (1 : ℝ) • _; rw [one_smul]; rfl
  let lam : VV ι N1 M1 c ⊕ W → ℝ := Sum.elim (fun v => l (.inl v) * m (σ (.inl v)) / k v) fun _ => 1
  have lam0 : ∀ u, 0 < lam u := by rintro (v | w); exacts [div_pos (mul_pos (hl _) (m0 _)) (hk v).1, one_pos]
  have Ψb : ∀ v, Ψ (gv N1 M1 c X C v, 0) = (l (.inl v) / k v) • y' (σ (.inl v)) := fun v => by
    have a := H (.inl v)
    rw [(hk v).2, show ((k v • gv N1 M1 c X C v, 0) : FF r) = k v • (gv N1 M1 c X C v, 0) by simp, map_smul] at a
    rw [div_eq_inv_mul, mul_smul, ← a, smul_smul, inv_mul_cancel₀ (hk v).1.ne', one_smul]
  have HΦ : ∀ v, Φ (gv N1 M1 c X C v) = lam (.inl v) • gw N1 M1 c X' C' z' (σ (.inl v)) := fun v => by
    show (Ψ (gv N1 M1 c X C v, 0)).1 = _
    rw [Ψb, Prod.smul_fst, ym, smul_smul]
    congr 1; show _ = l (.inl v) * m (σ (.inl v)) / k v; ring
  have snd0 : ∀ w, (Ψ (em w, 0)).2 = 0 := fun w => funext fun j => by
    let ψ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj j).comp ((LinearMap.snd ℝ F5 (Fin r → ℝ)).comp (Ψ.toLinearMap.comp ((LinearMap.inl ℝ F5 (Fin r → ℝ)).comp em)))
    have : ψ = 0 := by
      by_contra q
      have a := two cu _ q Finset.univ (fun t _ => by
        show (Ψ (em (side (N1 + c + 100 + 1) (col N1 X) t.val), 0)).2 j = 0
        have := Ψb (.inl t)
        obtain ⟨t', ht'⟩ := hc t
        rw [ht', (hk' _).2] at this
        have e : (em (side (N1 + c + 100 + 1) (col N1 X) t.val), (0 : Fin r → ℝ)) = (gv N1 M1 c X C (.inl t), 0) := rfl
        rw [e, this]; simp)
      rw [Finset.card_univ, ZMod.card] at a
      omega
    exact LinearMap.congr_fun this w
  obtain ⟨κ, κn, -, -, -, -, -, al⟩ := Ln.same_linB (C := C) (C' := C') (z' := z') (σ := σ) (Φ := Φ) (l := lam) hA hA' h h' big (fun w hw => by
      have a : Ψ (em w, 0) = 0 := Prod.ext hw (snd0 w)
      exact congrArg Prod.fst (Ψ.injective (a.trans (map_zero Ψ).symm))) lam0 hc HΦ
  obtain ⟨XX', hκ1⟩ : X = X' ∧ ∀ w, Φ (em w) = κ • em w := by
    rcases al with q | q
    · exact q
    · obtain ⟨a, ha⟩ := ne
      have := left a ha; have := left' _ (q a ha); linarith
  subst XX'
  have hκ : ∀ w, Ψ (em w, 0) = κ • (em w, 0) := fun w => Prod.ext (hκ1 w) (by rw [snd0]; simp)
  -- the factor is positive
  have κ0 : 0 < κ := by
    obtain ⟨la, hla⟩ := L'.pos
    have e : ∀ t, Ψ (gv N1 M1 c X C (.inl t), 0) = κ • (gv N1 M1 c X C' (.inl t), 0) := fun t => hκ (side (N1 + c + 100 + 1) (col N1 X) t.val)
    have a := congrArg la ((e 0).symm.trans (Ψb (.inl 0)))
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at a
    have b := hla (.inl (.inl 0))
    rw [(hk' _).2, show ((k' (.inl 0) • gv N1 M1 c X C' (.inl 0), 0) : FF r) = k' (.inl 0) • (gv N1 M1 c X C' (.inl 0), 0) by simp, map_smul, smul_eq_mul] at b
    have b := pos_of_mul_pos_right b (hk' _).1.le
    have d : 0 < κ * la (gv N1 M1 c X C' (.inl 0), 0) := by rw [a]; exact mul_pos (div_pos (hl _) (hk _).1) (hla _)
    exact pos_of_mul_pos_left d b.le
  refine ⟨rfl, κ, κ0, ?_⟩
  -- (B)
  have Hi : ∀ u, Ψ.symm (y' u) = (l (σ.symm u))⁻¹ • y (σ.symm u) := fun u => by
    have a := H (σ.symm u)
    rw [σ.apply_symm_apply] at a
    apply Ψ.injective
    rw [Ψ.apply_symm_apply, map_smul, a, smul_smul, inv_mul_cancel₀ (hl _).ne', one_smul]
  have hκi : ∀ w, Ψ.symm (em w, 0) = κ⁻¹ • (em w, 0) := fun w => by
    apply Ψ.injective
    rw [Ψ.apply_symm_apply, map_smul, hκ, smul_smul, inv_mul_cancel₀ κn, one_smul]
  have K1 := fun p v e => key (Ψ := Ψ.toLinearMap) κn hκ p v e
  have K2 := fun p v e => key (Ψ := Ψ.symm.toLinearMap) (inv_ne_zero κn) hκi p v e
  have tu : ∀ {p : ℝ} {v : VK r}, (∀ u, 0 ≤ Fv p v (y' u)) → KK (M1 + 100) (Lm Ψ.toLinearMap κ v + Om Ψ.toLinearMap κ p) := fun {p v} hv => L.kk (p := p) fun u => by
    rw [K1]
    show 0 ≤ κ⁻¹ * Fv p v (Ψ (y u))
    rw [H, Fv_smul]
    exact mul_nonneg (inv_pos.2 κ0).le (mul_nonneg (hl u).le (hv _))
  have tu' : ∀ {p : ℝ} {v : VK r}, (∀ u, 0 ≤ Fv p v (y u)) → KK (M1 + 100) (Lm Ψ.symm.toLinearMap κ⁻¹ v + Om Ψ.symm.toLinearMap κ⁻¹ p) := fun {p v} hv => L'.kk (p := p) fun u => by
    rw [K2]
    show 0 ≤ κ⁻¹⁻¹ * Fv p v (Ψ.symm (y' u))
    rw [Hi, Fv_smul, inv_inv]
    exact mul_nonneg κ0.le (mul_nonneg (inv_pos.2 (hl _)).le (hv _))
  set p : ℝ := (N1 : ℝ) + 100 with hp
  have i1 : ∀ v, Lm Ψ.symm.toLinearMap κ⁻¹ (Lm Ψ.toLinearMap κ v + Om Ψ.toLinearMap κ p) + Om Ψ.symm.toLinearMap κ⁻¹ p = v := fun v => Fv_ext (p := p) fun e => by
    rw [K2, K1]
    show κ⁻¹⁻¹ * (κ⁻¹ * Fv p v (Ψ (Ψ.symm e))) = _
    rw [Ψ.apply_symm_apply, ← mul_assoc, inv_mul_cancel₀ (inv_ne_zero κn), one_mul]
  have i2 : ∀ v, Lm Ψ.toLinearMap κ (Lm Ψ.symm.toLinearMap κ⁻¹ v + Om Ψ.symm.toLinearMap κ⁻¹ p) + Om Ψ.toLinearMap κ p = v := fun v => Fv_ext (p := p) fun e => by
    rw [K1, K2]
    show κ⁻¹ * (κ⁻¹⁻¹ * Fv p v (Ψ.symm (Ψ e))) = _
    rw [Ψ.symm_apply_apply, ← mul_assoc, mul_inv_cancel₀ (inv_ne_zero κn), one_mul]
  have g1 := fun v (hv : KK (M1 + 100) v) => tu (p := p) (v := v) (L'.non hM hv)
  have g2 := fun v (hv : KK (M1 + 100) v) => tu' (p := p) (v := v) (L.non hM hv)
  have Cu := cube (M := M1 + 100) (by omega) i1 i2 g1 g2
  obtain ⟨Bw, Bd⟩ := body (M := M1 + 100) (by omega) i1 i2 g1 g2
  have ki : κ⁻¹ ≠ 0 := inv_ne_zero κn
  have s3 : (Ψ eu3).2 = 0 := funext fun j => by
    have := (Bw (Pi.single j 1)).1
    simp only [Lm, LinearMap.coe_mk, AddHom.coe_mk, zero_mul, zero_add, Pi.single_apply, ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    exact (mul_eq_zero.1 this).resolve_left ki
  have s4 : (Ψ eu4).2 = 0 := funext fun j => by
    have := (Bw (Pi.single j 1)).2
    simp only [Lm, LinearMap.coe_mk, AddHom.coe_mk, zero_mul, zero_add, Pi.single_apply, ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    exact (mul_eq_zero.1 this).resolve_left ki
  have L13 : (Lm Ψ.toLinearMap κ (1, 0, 0)).1 = κ⁻¹ * (Ψ eu3).1 3 := by simp [Lm]
  have L14 : (Lm Ψ.toLinearMap κ (0, 1, 0)).1 = κ⁻¹ * (Ψ eu3).1 4 := by simp [Lm]
  have L23 : (Lm Ψ.toLinearMap κ (1, 0, 0)).2.1 = κ⁻¹ * (Ψ eu4).1 3 := by simp [Lm]
  have L24 : (Lm Ψ.toLinearMap κ (0, 1, 0)).2.1 = κ⁻¹ * (Ψ eu4).1 4 := by simp [Lm]
  have mu : ∀ {a b : ℝ}, κ⁻¹ * a = b → a = κ * b := fun {a b} h => by rw [← h, ← mul_assoc, mul_inv_cancel₀ κn, one_mul]
  rw [L13, L14, L23, L24] at Bd
  obtain ⟨o1, b3, b4, o2, d3, d4⟩ : κ⁻¹ * ba p (Ψ eu3) = 0 ∧ (Ψ eu3).1 3 = κ ∧ (Ψ eu3).1 4 = 0 ∧ κ⁻¹ * ba p (Ψ eu4) = 0 ∧ (Ψ eu4).1 3 = 0 ∧ (Ψ eu4).1 4 = κ := by
    rcases Bd with ⟨q1, q2, q3, q4, q5, q6⟩ | ⟨-, q2, q3, -, q5, q6⟩
    · exact ⟨q1, by rw [mu q2, mul_one], by rw [mu q3, mul_zero], q4, by rw [mu q5, mul_zero], by rw [mu q6, mul_one]⟩
    · exfalso
      have hr := PT4.Fw.rest hc
      have sp : ∀ e : Fin 5 → ℝ, Φ e = κ • em ![e 0, e 1, e 2] + (e 3 • (Ψ eu3).1 + e 4 • (Ψ eu4).1) := fun e => by
        show (Ψ (e, 0)).1 = _
        rw [split (e, 0)]
        simp only [map_add, map_sum, map_smul, hκ, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, Prod.fst_add, Prod.smul_fst]
      refine Ln.no_mirrorC (C := C) (C' := C') (z := z') (σ := σ) (Φ := Φ) (l := lam) hM hA' h big HΦ hr κ0 (fun e => ?_) fun e => ?_
      · rw [sp]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mu q2, mu q5]; push_cast; simp [PT4.Nls.em]; ring
      · rw [sp]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mu q3, mu q6]; simp [PT4.Nls.em]; ring
  -- (C)
  have M0 : (0 : ℝ) < ((M1 + 100 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M1 + 100)
  have pt2 : ∀ j : ℕ, j ≤ 1 → ba ((N1 : ℝ) + j) (Ψ eu3) = 0 ∧ ba ((N1 : ℝ) + j) (Ψ eu4) = 0 := fun j hj => by
    have a := (tu (p := (N1 : ℝ) + j) (v := vq 0 ∅) (L'.two j hj 0 (.inl rfl))).1
    have b := (tu (p := (N1 : ℝ) + j) (v := vq (M1 + 100) ∅) (L'.two j hj _ (.inr rfl))).1
    have e1 : ∀ q : ℕ, (Lm Ψ.toLinearMap κ (vq q ∅) + Om Ψ.toLinearMap κ ((N1 : ℝ) + j)).1 = (q : ℝ) + κ⁻¹ * ba ((N1 : ℝ) + j) (Ψ eu3) := fun q => by
      simp only [Lm, Om, vq, Prod.fst_add, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_coe, b3, b4, s3, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      rw [mul_comm (q : ℝ) κ, ← mul_assoc, inv_mul_cancel₀ κn, one_mul]
    have e2 : ∀ q : ℕ, (Lm Ψ.toLinearMap κ (vq q ∅) + Om Ψ.toLinearMap κ ((N1 : ℝ) + j)).2.1 = (q : ℝ) ^ 2 + κ⁻¹ * ba ((N1 : ℝ) + j) (Ψ eu4) := fun q => by
      simp only [Lm, Om, vq, Prod.fst_add, Prod.snd_add, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_coe, d3, d4, s4, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
      rw [mul_comm ((q : ℝ) ^ 2) κ, ← mul_assoc, inv_mul_cancel₀ κn, one_mul]
    rw [e1, e2] at a b
    have a1 := (a.bd (by omega)).1
    have b1 := (b.bd (by omega)).2
    have z : κ⁻¹ * ba ((N1 : ℝ) + j) (Ψ eu3) = 0 := by push_cast at a1 b1; linarith
    rw [z] at a
    have a2 := a.1 0 (by omega)
    have a3 := a.2
    push_cast at a2 a3
    have z' : κ⁻¹ * ba ((N1 : ℝ) + j) (Ψ eu4) = 0 := by linarith
    exact ⟨(mul_eq_zero.1 z).resolve_left ki, (mul_eq_zero.1 z').resolve_left ki⟩
  have three : ∀ {x0 x1 x2 : ℝ}, x0 + x1 * ((N1 : ℝ) + 100) + x2 * ((N1 : ℝ) + 100) ^ 2 = 0 → x0 + x1 * ((N1 : ℝ) + (0 : ℕ)) + x2 * ((N1 : ℝ) + (0 : ℕ)) ^ 2 = 0 → x0 + x1 * ((N1 : ℝ) + (1 : ℕ)) + x2 * ((N1 : ℝ) + (1 : ℕ)) ^ 2 = 0 → x0 = 0 ∧ x1 = 0 ∧ x2 = 0 := by
    intro x0 x1 x2 h1 h2 h3
    push_cast at h2 h3
    have i1 : x1 + x2 * (2 * N1 + 100) = 0 := by linarith
    have i2 : x1 + x2 * (2 * N1 + 1) = 0 := by linarith
    have i3 : x2 = 0 := by linarith
    subst i3
    have i4 : x1 = 0 := by linarith
    subst i4
    exact ⟨by linarith, rfl, rfl⟩
  have P3 : Ψ eu3 = κ • eu3 := by
    obtain ⟨a, b, d⟩ := three ((mul_eq_zero.1 o1).resolve_left ki) (pt2 0 (by omega)).1 (pt2 1 le_rfl).1
    refine Prod.ext (funext fun i => ?_) (by rw [s3]; simp [eu3])
    fin_cases i
    · simpa [eu3, u3] using a
    · simpa [eu3, u3] using b
    · simpa [eu3, u3] using d
    · simpa [eu3, u3] using b3
    · simpa [eu3, u3] using b4
  have P4 : Ψ eu4 = κ • eu4 := by
    obtain ⟨a, b, d⟩ := three ((mul_eq_zero.1 o2).resolve_left ki) (pt2 0 (by omega)).2 (pt2 1 le_rfl).2
    refine Prod.ext (funext fun i => ?_) (by rw [s4]; simp [eu4])
    fin_cases i
    · simpa [eu4, u4] using a
    · simpa [eu4, u4] using b
    · simpa [eu4, u4] using d
    · simpa [eu4, u4] using d3
    · simpa [eu4, u4] using d4
  refine ⟨fun e => ?_, fun j => ?_⟩
  · conv_lhs => rw [split (e, 0)]
    conv_rhs => rw [split (e, 0)]
    simp only [map_add, map_sum, map_smul, hκ, P3, P4, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, smul_add]
    rw [smul_comm (e 3) κ, smul_comm (e 4) κ]
  · have a := congrFun (Cu 1 0) j
    have b := congrFun (Cu 0 1) j
    simp only [Lm, LinearMap.coe_mk, AddHom.coe_mk, zero_mul, one_mul, zero_add, add_zero, Pi.zero_apply, Finset.sum_const_zero] at a b
    exact ⟨(mul_eq_zero.1 a).resolve_left ki, (mul_eq_zero.1 b).resolve_left ki⟩

end PT4.Syd.Rw
