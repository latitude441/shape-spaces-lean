/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Cone
public import Library.FacetGeneric.Pins

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`coneFrameR`: the cone part of the window facts for ANY REAL star.

Notes on the statements. The hypotheses with `Tr` are empty. The star is real. No cited theorem.

=== STATEMENTS
* ConeFrameR, coneFrameR : Here d = r + 4 and the vectors are in R^(r+5), for any r >= 0. For each real star there are further vectors and a basis of the hyperplane h0 = 0 with named signs: the statement `ConeFrameR` (`coneFrameR`).
-/

/-! # Facet family dim: cone

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Fdm.W

export PT4.Dm.W (Inc)

end PT4.Fdm.W

open Module Matrix Filter Topology

namespace PT4.Fdm.W

open PT4.Dm PT4.Dm.W

/-- no condition: -/
def Tr (_ : ℝ) : Prop := True

/-- all real numbers, in the place of the field of the algebraic numbers -/
noncomputable abbrev RA : Subfield ℝ := ⊤

theorem raI {x : ℝ} : x ∈ RA ↔ Tr x := ⟨fun _ => trivial, fun _ => Subfield.mem_top x⟩

theorem ra_rat (q : ℚ) : (q : ℝ) ∈ RA := Subfield.mem_top _

theorem ra_dot {n : Type} [Fintype n] {u v : n → ℝ} (_ : ∀ i, u i ∈ RA) (_ : ∀ i, v i ∈ RA) : u ⬝ᵥ v ∈ RA := Subfield.mem_top _

/-- `ConeFrame` without conditions on the numbers -/
def ConeFrameR (r : ℕ) : Prop :=
  ∀ (I V : Type) [Fintype I] [Fintype V] (h0 : EV (r + 5)) (P0 : I → EV (r + 5)) (y : V → EV (r + 5)) (inc : V → I → Prop),
    Star h0 P0 → Verts h0 P0 y inc → Inc inc → (∀ a, Tr (h0 a)) → (∀ e a, Tr (P0 e a)) → (∀ f a, Tr (y f a)) →
    ∃ (u0 : EV (r + 5)) (G : I → EV (r + 5)) (D : V ⊕ I → EV (r + 5)) (b : Fin 4 ⊕ Fin r → EV (r + 5)) (a : V ⊕ I → Fin 4 ⊕ Fin r → ℝ),
      ((∀ i, Tr (u0 i)) ∧ (∀ e i, Tr (G e i)) ∧ ∀ k i, Tr (b k i)) ∧
      (h0 ⬝ᵥ u0 < 0 ∧ ∀ e, 0 < P0 e ⬝ᵥ u0) ∧
      ((∀ e, h0 ⬝ᵥ G e = 0) ∧ (∀ e, P0 e ⬝ᵥ G e < 0) ∧ (∀ e e', e' ≠ e → 0 < P0 e ⬝ᵥ G e') ∧
        ∀ e e', e' ≠ e → (P0 e ⬝ᵥ G e) * (P0 e' ⬝ᵥ G e') < (P0 e ⬝ᵥ G e') * (P0 e' ⬝ᵥ G e)) ∧
      ((∀ k, h0 ⬝ᵥ b k = 0) ∧ LinearIndependent ℝ b ∧ (∀ c, Sum.elim y G c = ∑ k, a c k • b k) ∧ ∀ c, 0 < a c (.inl 1) ∧ 0 < a c (.inl 3)) ∧
      (∀ c, D c ⬝ᵥ Sum.elim y G c = 0) ∧ (∀ c c', c' ≠ c → 0 < D c ⬝ᵥ Sum.elim y G c') ∧ ∀ c, D c ⬝ᵥ b (.inl 0) ≠ 0

/-! ### tools -/
/-! ### the basis -/
theorem frame_basis {r : ℕ} {C : Type} [Fintype C] [Nonempty C] {h0 S p q : EV (r + 5)} {T D : C → EV (r + 5)} (hp : h0 ⬝ᵥ p = 1) (Sp : S ⬝ᵥ p = 0) (hq : h0 ⬝ᵥ q = 0) (Sq : S ⬝ᵥ q = 1)
    (ah : ∀ i, h0 i ∈ RA) (aS : ∀ i, S i ∈ RA) (ap : ∀ i, p i ∈ RA) (aq : ∀ i, q i ∈ RA) (T0 : ∀ c, h0 ⬝ᵥ T c = 0) (TS : ∀ c, 0 < S ⬝ᵥ T c) (hD : ∀ c, ∃ w, h0 ⬝ᵥ w = 0 ∧ S ⬝ᵥ w = 0 ∧ D c ⬝ᵥ w ≠ 0) :
    ∃ (b : Fin 4 ⊕ Fin r → EV (r + 5)) (a : C → Fin 4 ⊕ Fin r → ℝ), (∀ k i, b k i ∈ RA) ∧ (∀ k, h0 ⬝ᵥ b k = 0) ∧ LinearIndependent ℝ b ∧ (∀ c, T c = ∑ k, a c k • b k) ∧
      (∀ c, 0 < a c (.inl 1) ∧ 0 < a c (.inl 3)) ∧ ∀ c, D c ⬝ᵥ b (.inl 0) ≠ 0 := by
  classical
  let Λ : EV (r + 5) →ₗ[ℝ] ℝ × ℝ := (vd h0).prod (vd S)
  have hΛ : ∀ v, Λ v = (h0 ⬝ᵥ v, S ⬝ᵥ v) := fun v => rfl
  let W : Submodule ℝ (EV (r + 5)) := LinearMap.ker Λ
  have mW : ∀ v, v ∈ W ↔ h0 ⬝ᵥ v = 0 ∧ S ⬝ᵥ v = 0 := fun v => by rw [LinearMap.mem_ker, hΛ, Prod.mk_eq_zero]
  have fW : finrank ℝ W = r + 3 := by
    have sj : Function.Surjective Λ := fun x => ⟨x.1 • p + x.2 • q, by
      rw [hΛ, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul, hp, Sp, hq, Sq]; simp⟩
    have := LinearMap.finrank_range_add_finrank_ker Λ
    rw [LinearMap.range_eq_top.2 sj, finrank_top, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun] at this
    show finrank ℝ (LinearMap.ker Λ) = _
    omega
  obtain ⟨w, hw, wD⟩ := avoid (W := W) (D := D) fun c => by obtain ⟨w, h1, h2, h3⟩ := hD c; exact ⟨w, (mW w).2 ⟨h1, h2⟩, h3⟩
  have w0 : (⟨w, hw⟩ : W) ≠ 0 := fun k => by
    have : w = 0 := congrArg Subtype.val k
    exact wD (Classical.arbitrary C) (by rw [this, dotProduct_zero])
  obtain ⟨v, vi, v0⟩ := ext_li w0 (r + 2) (by omega)
  -- algebraic vectors near
  have pW : ∀ x, prj h0 S p q x ∈ W := fun x => (mW _).2 ⟨by
      unfold prj; rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, hp, hq]; simp, by
      unfold prj; rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, Sp, Sq]; simp⟩
  have pf : ∀ x ∈ W, prj h0 S p q x = x := fun x hx => by
    obtain ⟨h1, h2⟩ := (mW x).1 hx
    unfold prj; rw [h1, h2]; simp
  have pc : Continuous (prj h0 S p q) := by
    have a1 := dot_c h0; have a2 := dot_c S
    unfold prj; fun_prop
  let Φ : (Fin (r + 3) → EV (r + 5)) → Fin (r + 3) → EV (r + 5) := fun f i => prj h0 S p q (f i)
  have cΦ : Continuous Φ := continuous_pi fun i => pc.comp (continuous_apply i)
  have Φv : Φ (fun i => (v i : EV (r + 5))) = fun i => (v i : EV (r + 5)) := funext fun i => pf _ (v i).2
  have vi' : LinearIndependent ℝ fun i => (v i : EV (r + 5)) := vi.map' W.subtype (Submodule.ker_subtype W)
  have ev : ∀ᶠ f in 𝓝 (fun i => (v i : EV (r + 5))), LinearIndependent ℝ (Φ f) ∧ ∀ c, D c ⬝ᵥ Φ f 0 ≠ 0 := by
    have o1 : ∀ᶠ g in 𝓝 (Φ fun i => (v i : EV (r + 5))), LinearIndependent ℝ g := by
      rw [Φv]; exact isOpen_setOfPred_linearIndependent.mem_nhds vi'
    have o2 : ∀ᶠ g in 𝓝 (Φ fun i => (v i : EV (r + 5))), ∀ c, D c ⬝ᵥ g 0 ≠ 0 := by
      rw [Φv]
      refine eventually_all.2 fun c => ?_
      have cn : Continuous fun g : Fin (r + 3) → EV (r + 5) => D c ⬝ᵥ g 0 := (dot_c _).comp (continuous_apply 0)
      refine cn.continuousAt.eventually (isOpen_ne.mem_nhds ?_)
      show D c ⬝ᵥ (v 0 : EV (r + 5)) ≠ 0
      rw [v0]; exact wD c
    exact cΦ.continuousAt.eventually (o1.and o2)
  obtain ⟨f, -, ui, uD⟩ := PT4.Dm.W.rat_near ev
  have fa : ∀ i a, f i a ∈ RA := fun _ _ => Subfield.mem_top _
  obtain ⟨u, hu⟩ : ∃ u, u = Φ f := ⟨_, rfl⟩
  rw [← hu] at ui uD
  have uW : ∀ i, u i ∈ W := fun i => by rw [hu]; exact pW _
  have uh : ∀ i, h0 ⬝ᵥ u i = 0 := fun i => ((mW _).1 (uW i)).1
  have uS : ∀ i, S ⬝ᵥ u i = 0 := fun i => ((mW _).1 (uW i)).2
  have ua : ∀ i a, u i a ∈ RA := fun i a => by
    rw [hu]
    show f i a - (h0 ⬝ᵥ f i) * p a - (S ⬝ᵥ f i) * q a ∈ RA
    exact sub_mem (sub_mem (fa i a) (mul_mem (ra_dot ah (fa i)) (ap a))) (mul_mem (ra_dot aS (fa i)) (aq a))
  have sp : Submodule.span ℝ (Set.range u) = W := Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact uW i)) (by rw [finrank_span_eq_card ui, fW, Fintype.card_fin])
  have co : ∀ c, ∃ τ : Fin (r + 3) → ℝ, ∑ i, τ i • u i = T c - (S ⬝ᵥ T c) • q := fun c => by
    refine Submodule.mem_span_range_iff_exists_fun ℝ |>.1 ?_
    rw [sp, mW]
    exact ⟨by rw [dotProduct_sub, dotProduct_smul, hq, T0]; simp, by rw [dotProduct_sub, dotProduct_smul, Sq]; simp⟩
  choose τ hτ using co
  let i2 : Fin (r + 3) := Fin.succ (Fin.succ 0)
  obtain ⟨M, M0, hM⟩ : ∃ M : ℕ, (0 : ℝ) < M ∧ ∀ c, |τ c i2| < M * (S ⬝ᵥ T c) := by
    have e1 : ∀ᶠ M : ℕ in atTop, ∀ c, |τ c i2| / (S ⬝ᵥ T c) < M := eventually_all.2 fun c => tendsto_natCast_atTop_atTop.eventually_gt_atTop _
    obtain ⟨M, h1, h2⟩ := (e1.and (eventually_gt_atTop 0)).exists
    exact ⟨M, by exact_mod_cast h2, fun c => (div_lt_iff₀ (TS c)).1 (h1 c)⟩
  have Ma : (M : ℝ) ∈ RA := by exact_mod_cast ra_rat (M : ℚ)
  let b : Fin 4 ⊕ Fin r → EV (r + 5) := Sum.elim ![u 0, q - (M : ℝ) • u i2, u (Fin.succ 0), q + (M : ℝ) • u i2] fun j => u j.succ.succ.succ
  let a : C → Fin 4 ⊕ Fin r → ℝ := fun c => Sum.elim ![τ c 0, (S ⬝ᵥ T c - τ c i2 / M) / 2, τ c (Fin.succ 0), (S ⬝ᵥ T c + τ c i2 / M) / 2] fun j => τ c j.succ.succ.succ
  refine ⟨b, a, ?_, ?_, ?_, fun c => ?_, fun c => ?_, fun c => uD c⟩
  · rintro (k | j) i
    · fin_cases k
      · exact ua _ i
      · exact sub_mem (aq i) (mul_mem Ma (ua _ i))
      · exact ua _ i
      · exact add_mem (aq i) (mul_mem Ma (ua _ i))
    · exact ua _ i
  · rintro (k | j)
    · fin_cases k
      · exact uh _
      · show h0 ⬝ᵥ (q - (M : ℝ) • u i2) = 0
        rw [dotProduct_sub, dotProduct_smul, hq, uh]; simp
      · exact uh _
      · show h0 ⬝ᵥ (q + (M : ℝ) • u i2) = 0
        rw [dotProduct_add, dotProduct_smul, hq, uh]; simp
    · exact uh _
  · refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    rw [Fintype.sum_sum_type, Fin.sum_univ_four] at hg
    have hg : g (.inl 0) • u 0 + g (.inl 1) • (q - (M : ℝ) • u i2) + g (.inl 2) • u (Fin.succ 0) + g (.inl 3) • (q + (M : ℝ) • u i2) + ∑ j : Fin r, g (.inr j) • u j.succ.succ.succ = 0 := hg
    have s1 : g (.inl 1) + g (.inl 3) = 0 := by
      have := congrArg (S ⬝ᵥ ·) hg
      simpa only [dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_sum, uS, Sq, smul_eq_mul, mul_zero, mul_one, sub_zero, add_zero, zero_add, Finset.sum_const_zero, dotProduct_zero] using this
    let gg : Fin (r + 3) → ℝ := Fin.cons (g (.inl 0)) (Fin.cons (g (.inl 2)) (Fin.cons (M * (g (.inl 3) - g (.inl 1))) fun j => g (.inr j) : Fin (r + 1) → ℝ) : Fin (r + 2) → ℝ)
    have z := Fintype.linearIndependent_iff.1 ui gg (by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      show g (.inl 0) • u 0 + (g (.inl 2) • u (Fin.succ 0) + ((M * (g (.inl 3) - g (.inl 1))) • u i2 + ∑ j : Fin r, g (.inr j) • u j.succ.succ.succ)) = 0
      rw [← hg]
      have : g (.inl 3) = -g (.inl 1) := by linarith
      rw [this]
      module)
    have z0 : g (.inl 0) = 0 := z 0
    have z1 : g (.inl 2) = 0 := z (Fin.succ 0)
    have z2 : (M : ℝ) * (g (.inl 3) - g (.inl 1)) = 0 := z i2
    have z2 := (mul_eq_zero.1 z2).resolve_left M0.ne'
    rintro (k | j)
    · fin_cases k
      · exact z0
      · show g (.inl 1) = 0; linarith
      · exact z1
      · show g (.inl 3) = 0; linarith
    · exact z j.succ.succ.succ
  · rw [Fintype.sum_sum_type, Fin.sum_univ_four]
    show T c = τ c 0 • u 0 + ((S ⬝ᵥ T c - τ c i2 / M) / 2) • (q - (M : ℝ) • u i2) + τ c (Fin.succ 0) • u (Fin.succ 0) + ((S ⬝ᵥ T c + τ c i2 / M) / 2) • (q + (M : ℝ) • u i2) + ∑ j : Fin r, τ c j.succ.succ.succ • u j.succ.succ.succ
    have h := hτ c
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    have h : τ c 0 • u 0 + (τ c (Fin.succ 0) • u (Fin.succ 0) + (τ c i2 • u i2 + ∑ j : Fin r, τ c j.succ.succ.succ • u j.succ.succ.succ)) = T c - (S ⬝ᵥ T c) • q := h
    have m1 : τ c i2 = M * (τ c i2 / M) := by field_simp
    rw [m1] at h
    generalize τ c i2 / M = x at h ⊢
    generalize S ⬝ᵥ T c = s at h ⊢
    rw [eq_sub_iff_add_eq] at h
    rw [← h]
    module
  · have := abs_lt.1 (hM c)
    have e : ∀ x : ℝ, |x| < M * (S ⬝ᵥ T c) → |x / M| < S ⬝ᵥ T c := fun x hx => by rw [abs_div, abs_of_pos M0, div_lt_iff₀ M0]; linarith
    have := abs_lt.1 (e _ (hM c))
    exact ⟨show 0 < (S ⬝ᵥ T c - τ c i2 / M) / 2 by linarith, show 0 < (S ⬝ᵥ T c + τ c i2 / M) / 2 by linarith⟩

/-! ### the cone -/
theorem coneFrameR (r : ℕ) : ConeFrameR r := by
  classical
  intro I V _ _ h0 P y inc St Ve In ah aP ay
  have ah : ∀ a, h0 a ∈ RA := fun a => raI.2 (ah a)
  have aP : ∀ e a, P e a ∈ RA := fun e a => raI.2 (aP e a)
  have ay : ∀ f a, y f a ∈ RA := fun f a => raI.2 (ay f a)
  have hI : Nonempty I := by
    by_contra k
    have : IsEmpty I := not_nonempty_iff.1 k
    -- a vector of the hyperplane that is not 0
    obtain ⟨z, z0, hz⟩ : ∃ z : EV (r + 5), z ≠ 0 ∧ h0 ⬝ᵥ z = 0 := by
      by_cases c : h0 0 = 0
      · exact ⟨Pi.single 0 1, fun k => by simpa using congrFun k 0, by simp [c]⟩
      · refine ⟨h0 1 • Pi.single 0 1 - h0 0 • Pi.single 1 1, fun k => c ?_, by simp [dotProduct_sub]; ring⟩
        have := congrFun k 1
        simpa using this
    exact z0 (St.pt z hz fun e => isEmptyElim e)
  obtain ⟨S, hS⟩ : ∃ S : EV (r + 5), S = ∑ e, P e := ⟨_, rfl⟩
  have Sv : ∀ x, S ⬝ᵥ x = ∑ e, P e ⬝ᵥ x := fun x => by rw [hS, sum_dotProduct]
  have pyn : ∀ e f, 0 ≤ P e ⬝ᵥ y f := fun e f => (Ve.tab e f).1
  have pyp : ∀ e f, ¬ inc f e → 0 < P e ⬝ᵥ y f := fun e f k => lt_of_le_of_ne (pyn e f) fun q => k ((Ve.tab e f).2.1 q.symm)
  have Sy : ∀ f, 0 < S ⬝ᵥ y f := fun f => by
    rw [Sv]
    obtain ⟨e, he⟩ : ∃ e, P e ⬝ᵥ y f ≠ 0 := by
      by_contra k; push Not at k; exact Ve.ne f (St.pt _ (Ve.h f) k)
    exact Finset.sum_pos' (fun e _ => pyn e f) ⟨e, Finset.mem_univ e, lt_of_le_of_ne (pyn e f) (Ne.symm he)⟩
  -- the inner vectors z e of the second facets
  let z : I → EV (r + 5) := fun e => ∑ f, (if inc f e then (1 : ℝ) else 0) • y f
  have zv : ∀ (Q : EV (r + 5)) e, Q ⬝ᵥ z e = ∑ f, if inc f e then Q ⬝ᵥ y f else 0 := fun Q e => by
    show Q ⬝ᵥ ∑ f, _ = _
    rw [dotProduct_sum]; refine Finset.sum_congr rfl fun f _ => ?_
    rw [dotProduct_smul, smul_eq_mul]; split_ifs <;> simp
  have zpos : ∀ Q : EV (r + 5), (∀ f, 0 ≤ Q ⬝ᵥ y f) → ∀ e f, inc f e → 0 < Q ⬝ᵥ y f → 0 < Q ⬝ᵥ z e := fun Q hQ e f h1 h2 => by
    rw [zv]
    exact Finset.sum_pos' (fun f _ => by split_ifs; exacts [hQ f, le_refl _]) ⟨f, Finset.mem_univ f, by rw [ite_eq_left h1]; exact h2⟩
  have z0 : ∀ e, P e ⬝ᵥ z e = 0 := fun e => by
    rw [zv]; refine Finset.sum_eq_zero fun f _ => ?_
    split_ifs with k; exacts [(Ve.tab e f).2.2 k, rfl]
  have zp : ∀ e e', e' ≠ e → 0 < P e ⬝ᵥ z e' := fun e e' k => by
    obtain ⟨x, x1, x2, x3⟩ := St.fac e'
    obtain ⟨c, c0, hc⟩ := Ve.gen x x1 fun e'' => by
      by_cases q : e'' = e'
      · rw [q, x2]
      · exact (x3 e'' q).le
    have h1 : ∑ f, c f * (P e' ⬝ᵥ y f) = 0 := by
      rw [← x2, hc, dotProduct_sum]; exact Finset.sum_congr rfl fun f _ => by rw [dotProduct_smul, smul_eq_mul]
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun f _ => mul_nonneg (c0 f) (pyn e' f)).1 h1
    have h3 : 0 < ∑ f, c f * (P e ⬝ᵥ y f) := by
      have := x3 e (Ne.symm k)
      rw [hc, dotProduct_sum] at this
      simpa only [dotProduct_smul, smul_eq_mul] using this
    obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3.ne'
    have cf : c f ≠ 0 := fun q => hf (by rw [q, zero_mul])
    have pf : P e ⬝ᵥ y f ≠ 0 := fun q => hf (by rw [q, mul_zero])
    refine zpos (P e) (pyn e) e' f ((Ve.tab e' f).2.1 ((mul_eq_zero.1 (h2 f (Finset.mem_univ f))).resolve_left cf)) (lt_of_le_of_ne (pyn e f) (Ne.symm pf))
  let v : EV (r + 5) := ∑ f, y f
  have vv : ∀ Q : EV (r + 5), Q ⬝ᵥ v = ∑ f, Q ⬝ᵥ y f := fun Q => dotProduct_sum _ _ _
  obtain ⟨Df, hDf⟩ : ∃ Df : V → EV (r + 5), ∀ f, Df f = ∑ e, (if inc f e then (1 : ℝ) else 0) • P e := ⟨_, fun _ => rfl⟩
  have Dv : ∀ f x, Df f ⬝ᵥ x = ∑ e, if inc f e then P e ⬝ᵥ x else 0 := fun f x => by
    rw [hDf, sum_dotProduct]; refine Finset.sum_congr rfl fun e _ => ?_
    rw [smul_dotProduct, smul_eq_mul]; split_ifs <;> simp
  have Dpos : ∀ f x, (∀ e, 0 ≤ P e ⬝ᵥ x) → ∀ e, inc f e → 0 < P e ⬝ᵥ x → 0 < Df f ⬝ᵥ x := fun f x hx e h1 h2 => by
    rw [Dv]
    exact Finset.sum_pos' (fun e _ => by split_ifs; exacts [hx e, le_refl _]) ⟨e, Finset.mem_univ e, by rw [ite_eq_left h1]; exact h2⟩
  have zn : ∀ e e', 0 ≤ P e ⬝ᵥ z e' := fun e e' => by
    by_cases k : e' = e
    · rw [k, z0]
    · exact (zp e e' k).le
  have Dz : ∀ f e, 0 < Df f ⬝ᵥ z e := fun f e => by
    obtain ⟨e1, e2, ne, h1, h2⟩ := In.two f
    by_cases k : e = e1
    · exact Dpos f _ (fun e' => zn e' e) e2 h2 (zp e2 e (by rw [k]; exact ne))
    · exact Dpos f _ (fun e' => zn e' e) e1 h1 (zp e1 e k)
  have Sz : ∀ e, 0 < S ⬝ᵥ z e := fun e => by
    obtain ⟨f, hf⟩ := In.ex e
    exact zpos S (fun f => (Sy f).le) e f hf (Sy f)
  -- e has a vertex that is not on it
  have Pv : ∀ e, 0 < P e ⬝ᵥ v := fun e => by
    obtain ⟨f, hf⟩ := In.ex e
    obtain ⟨e1, e2, ne, -, -⟩ := In.two f
    obtain ⟨e', he'⟩ : ∃ e', e' ≠ e := by
      by_cases k : e1 = e
      · exact ⟨e2, fun q => ne (k.trans q.symm)⟩
      · exact ⟨e1, k⟩
    have h := zp e e' he'
    rw [zv] at h
    obtain ⟨f', -, hf'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    have h2 : P e ⬝ᵥ y f' ≠ 0 := fun q => hf' (by rw [q]; split_ifs <;> rfl)
    rw [vv]
    exact Finset.sum_pos' (fun f _ => pyn e f) ⟨f', Finset.mem_univ f', lt_of_le_of_ne (pyn e f') (Ne.symm h2)⟩
  -- the choice of t
  obtain ⟨t, t0, ⟨t1, t2⟩, t3, t4⟩ := PT4.Fb.rat_ev (p := fun t => ((∀ e e', e' ≠ e → 0 < P e ⬝ᵥ z e' - t * (P e ⬝ᵥ v)) ∧
      ∀ e e', e' ≠ e → t * (P e ⬝ᵥ v) * (t * (P e' ⬝ᵥ v)) < (P e ⬝ᵥ z e' - t * (P e ⬝ᵥ v)) * (P e' ⬝ᵥ z e - t * (P e' ⬝ᵥ v))) ∧ (∀ e, 0 < S ⬝ᵥ z e - t * (S ⬝ᵥ v)) ∧ ∀ f e, 0 < Df f ⬝ᵥ z e - t * (Df f ⬝ᵥ v)) (by
    refine ((eventually_all.2 fun e => eventually_all.2 fun e' => ?_).and (eventually_all.2 fun e => eventually_all.2 fun e' => ?_)).and ((eventually_all.2 fun e => lin_ev _ (Sz e)).and (eventually_all.2 fun f => eventually_all.2 fun e => lin_ev _ (Dz f e)))
    · by_cases k : e' = e
      · exact Eventually.of_forall fun t q => absurd k q
      · exact (lin_ev _ (zp e e' k)).mono fun t h _ => h
    · by_cases k : e' = e
      · exact Eventually.of_forall fun t q => absurd k q
      · have cn : Continuous fun t : ℝ => (P e ⬝ᵥ z e' - t * (P e ⬝ᵥ v)) * (P e' ⬝ᵥ z e - t * (P e' ⬝ᵥ v)) - t * (P e ⬝ᵥ v) * (t * (P e' ⬝ᵥ v)) := by fun_prop
        have c0 : 0 < (P e ⬝ᵥ z e' - 0 * (P e ⬝ᵥ v)) * (P e' ⬝ᵥ z e - 0 * (P e' ⬝ᵥ v)) - 0 * (P e ⬝ᵥ v) * (0 * (P e' ⬝ᵥ v)) := by
          simp only [zero_mul, mul_zero, sub_zero]; exact mul_pos (zp e e' k) (zp e' e (Ne.symm k))
        have := (cn.continuousAt.eventually (lt_mem_nhds c0)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
        exact this.mono fun t h _ => sub_pos.1 h)
  let G : I → EV (r + 5) := fun e => z e - (t : ℝ) • v
  have Gv : ∀ (Q : EV (r + 5)) e, Q ⬝ᵥ G e = Q ⬝ᵥ z e - t * (Q ⬝ᵥ v) := fun Q e => by
    show Q ⬝ᵥ (z e - (t : ℝ) • v) = _; rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have Gee : ∀ e, P e ⬝ᵥ G e = -(t * (P e ⬝ᵥ v)) := fun e => by rw [Gv, z0, zero_sub]
  have Gn : ∀ e, P e ⬝ᵥ G e < 0 := fun e => by rw [Gee]; exact neg_neg_of_pos (mul_pos t0 (Pv e))
  have Gp : ∀ e e', e' ≠ e → 0 < P e ⬝ᵥ G e' := fun e e' k => by rw [Gv]; exact t1 e e' k
  have GS : ∀ e, 0 < S ⬝ᵥ G e := fun e => by rw [Gv]; exact t3 e
  have h0z : ∀ e, h0 ⬝ᵥ z e = 0 := fun e => by rw [zv]; exact Finset.sum_eq_zero fun f _ => by rw [Ve.h, ite_self]
  have h0v : h0 ⬝ᵥ v = 0 := by rw [vv]; exact Finset.sum_eq_zero fun f _ => Ve.h f
  have h0G : ∀ e, h0 ⬝ᵥ G e = 0 := fun e => by rw [Gv, h0z, h0v, mul_zero, sub_zero]
  have va : ∀ a, v a ∈ RA := fun a => by
    show (∑ f, y f) a ∈ RA; rw [Finset.sum_apply]; exact sum_mem fun f _ => ay f a
  have za : ∀ e a, z e a ∈ RA := fun e a => by
    show (∑ f, (if inc f e then (1 : ℝ) else 0) • y f) a ∈ RA
    rw [Finset.sum_apply]
    refine sum_mem fun f _ => mul_mem ?_ (ay f a)
    split_ifs; exacts [one_mem _, zero_mem _]
  have Ga : ∀ e a, G e a ∈ RA := fun e a => sub_mem (za e a) (mul_mem (ra_rat t) (va a))
  have Sa : ∀ a, S a ∈ RA := fun a => by rw [hS, Finset.sum_apply]; exact sum_mem fun e _ => aP e a
  -- the vector u0
  obtain ⟨u1, hu1, hu2⟩ := St.up
  obtain ⟨u0', -, uh, uP⟩ := PT4.Dm.W.rat_near (ι := Unit) (v := fun _ => u1) (U := fun f => h0 ⬝ᵥ f () < 0 ∧ ∀ e, 0 < P e ⬝ᵥ f ()) (by
    refine Eventually.and ?_ (eventually_all.2 fun e => ?_)
    · exact ((dot_c h0).comp (continuous_apply ())).continuousAt.eventually (gt_mem_nhds hu1)
    · exact ((dot_c (P e)).comp (continuous_apply ())).continuousAt.eventually (lt_mem_nhds (hu2 e)))
  obtain ⟨u0, hu0⟩ : ∃ u0, u0 = u0' () := ⟨_, rfl⟩
  have ua : ∀ a, u0 a ∈ RA := fun a => by exact Subfield.mem_top _
  rw [← hu0] at uh uP
  -- the forms D
  let D : V ⊕ I → EV (r + 5) := Sum.elim Df fun e => P e + (-(P e ⬝ᵥ G e) / (S ⬝ᵥ G e)) • S
  have DI : ∀ e x, D (.inr e) ⬝ᵥ x = P e ⬝ᵥ x + -(P e ⬝ᵥ G e) / (S ⬝ᵥ G e) * (S ⬝ᵥ x) := fun e x => by
    show (P e + _ • S) ⬝ᵥ x = _; rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  have sp : ∀ e, 0 < -(P e ⬝ᵥ G e) / (S ⬝ᵥ G e) := fun e => div_pos (neg_pos.2 (Gn e)) (GS e)
  let T : V ⊕ I → EV (r + 5) := Sum.elim y G
  have D0 : ∀ c, D c ⬝ᵥ T c = 0 := by
    rintro (f | e)
    · show Df f ⬝ᵥ y f = 0
      rw [Dv]; refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with k; exacts [(Ve.tab e f).2.2 k, rfl]
    · show D (.inr e) ⬝ᵥ G e = 0
      rw [DI, div_mul_cancel₀ _ (GS e).ne', add_neg_cancel]
  have D1 : ∀ c c', c' ≠ c → 0 < D c ⬝ᵥ T c' := by
    rintro (f | e) (f' | e') k
    · show 0 < Df f ⬝ᵥ y f'
      obtain ⟨e, h1, h2⟩ : ∃ e, inc f e ∧ ¬ inc f' e := by
        by_contra q; push Not at q; exact k (congrArg Sum.inl (In.inj f f' q).symm)
      exact Dpos f _ (fun e => pyn e f') e h1 (pyp e f' h2)
    · show 0 < Df f ⬝ᵥ G e'
      rw [Gv]; exact t4 f e'
    · show 0 < D (.inr e) ⬝ᵥ y f'
      rw [DI]; exact add_pos_of_nonneg_of_pos (pyn e f') (mul_pos (sp e) (Sy f'))
    · show 0 < D (.inr e) ⬝ᵥ G e'
      rw [DI]; exact add_pos (Gp e e' fun q => k (congrArg Sum.inr q)) (mul_pos (sp e) (GS e'))
  have T0 : ∀ c, h0 ⬝ᵥ T c = 0 := by rintro (f | e); exacts [Ve.h f, h0G e]
  have TS : ∀ c, 0 < S ⬝ᵥ T c := by rintro (f | e); exacts [Sy f, GS e]
  obtain ⟨e0⟩ := hI
  obtain ⟨f0, -⟩ := In.ex e0
  have : Nonempty (V ⊕ I) := ⟨.inl f0⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (S ⬝ᵥ y f0)⁻¹ • y f0 := ⟨_, rfl⟩
  have q0 : h0 ⬝ᵥ q = 0 := by rw [hq, dotProduct_smul, Ve.h, smul_zero]
  have q1 : S ⬝ᵥ q = 1 := by rw [hq, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ (Sy f0).ne']
  have qa : ∀ a, q a ∈ RA := fun a => by rw [hq]; exact mul_mem (inv_mem (ra_dot Sa (ay f0))) (ay f0 a)
  obtain ⟨p, hp⟩ : ∃ p, p = (h0 ⬝ᵥ u0)⁻¹ • (u0 - (S ⬝ᵥ u0) • q) := ⟨_, rfl⟩
  have p0 : h0 ⬝ᵥ p = 1 := by rw [hp, dotProduct_smul, dotProduct_sub, dotProduct_smul, q0, smul_zero, sub_zero, smul_eq_mul, inv_mul_cancel₀ uh.ne]
  have p1 : S ⬝ᵥ p = 0 := by rw [hp, dotProduct_smul, dotProduct_sub, dotProduct_smul, q1, smul_eq_mul, smul_eq_mul, mul_one, sub_self, mul_zero]
  have pa : ∀ a, p a ∈ RA := fun a => by
    rw [hp]; exact mul_mem (inv_mem (ra_dot ah ua)) (sub_mem (ua a) (mul_mem (ra_dot Sa ua) (qa a)))
  obtain ⟨b, a, b1, b2, b3, b4, b5, b6⟩ := frame_basis (T := T) (D := D) p0 p1 q0 q1 ah Sa pa qa T0 TS fun c => by
    obtain ⟨c', hc⟩ : ∃ c', c' ≠ c := by
      rcases c with f | e
      · exact ⟨.inr e0, by simp⟩
      · exact ⟨.inl f0, by simp⟩
    refine ⟨T c' - (S ⬝ᵥ T c' / S ⬝ᵥ T c) • T c, ?_, ?_, ?_⟩
    · rw [dotProduct_sub, dotProduct_smul, T0, T0, smul_zero, sub_zero]
    · rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ (TS c).ne', sub_self]
    · rw [dotProduct_sub, dotProduct_smul, D0, smul_zero, sub_zero]; exact (D1 c c' hc).ne'
  refine ⟨u0, G, D, b, a, ⟨fun i => raI.1 (ua i), fun e i => raI.1 (Ga e i), fun k i => raI.1 (b1 k i)⟩, ⟨uh, uP⟩, ⟨h0G, Gn, Gp, fun e e' k => ?_⟩, ⟨b2, b3, b4, b5⟩, D0, D1, b6⟩
  rw [Gee, Gee, neg_mul_neg, Gv, Gv]; exact t2 e e' k

end PT4.Fdm.W
