/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.RoadDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE LEMMA `Gauge`.
n_jB = -m_jB/m_jB(c_j). Take D > 0 with (phi_i + D n_iB)(p_jv) < 1 for i /= j (finitely many conditions; at D = 0 they hold). k = tau D/(2(1 + tau D)), so 0 < k < 1 and tau (D/2 - k D) = k. Take e > 0 with e sum_(f in A) |f(p_jv)| < k. The forms are phi_j; phi_j + (D/2) n_jB; (1 - k)(phi_j + D n_jB) + e sum_(f in A) (+-f), all signs. h = their maximum.
At each p_jv all forms are <= 1 = phi_j(p_jv), so h = phi_j on the cone of p_j. If h = phi_j at x, then n_jB(x) <= 0 for all B, so x is in the cone. h >= phi_j for all j and sum a_j phi_j = 0 give h >= 0; h(x) = 0 gives phi_j(x) = 0 = h(x) for all j, so x = sum b_v p_jv with sum b_v = 0, x = 0. Let phi_j + (D/2) n_jB = h at x and t = n_jB(x). Then t >= 0, t >= n_jB'(x) for all B', and the third kind with the right signs gives (D/2 - k D) t <= k phi_j(x), so t <= tau phi_j(x). The point x + t c_j is in the cone of p_j and on the facet B, so it is sum b_v p_jv with v on B, sum b_v = phi_j(x) + t. So x = s c_j + sum (b_v/(1 + tau)) (c_j + (1 + tau)(p_jv - c_j)) with s = tau (phi_j(x) + t)/(1 + tau) - t >= 0. Let a form of the third kind be h at x. The right signs give sum |f(x)|, so each sign is right: f(x) has the sign of f in this form.

Notes on the statements. The hypothesis "each 2-face is a triangle" is not used. No cited theorem.

=== STATEMENTS
* fin_small : One small number for finitely many strict inequalities
-/

/-! # Facets joint compact: gauge

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Jq

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp

/-- one small number for finitely many strict inequalities -/
theorem fin_small {ι : Type} [Finite ι] {a b : ι → ℝ} (h : ∀ i, 0 < a i) : ∃ D : ℝ, 0 < D ∧ ∀ i, D * b i < a i := by
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, t * b i < a i := eventually_all.2 fun i => by
    have c : Continuous fun t : ℝ => t * b i := by fun_prop
    exact nhdsWithin_le_nhds (c.continuousAt.eventually (gt_mem_nhds (by simpa using h i)))
  obtain ⟨D, h1, h2⟩ := (ev.and self_mem_nhdsWithin).exists
  exact ⟨D, h2, h1⟩

theorem gauge : Gauge := by
  classical
  intro J _ U Φ _ _ p m Z φ a c J2 C τ τ0 A
  have P := fun j => (C.fam j).pol ()
  have tb := fun j => (C.fam j).tab ()
  have M0 := C.inn ()
  obtain ⟨n, hn⟩ : ∃ n : ∀ j, Φ j → EV 4, ∀ j B x, n j B ⬝ᵥ x = -(m () j B ⬝ᵥ x) / (m () j B ⬝ᵥ c j ()) :=
    ⟨fun j B => (-(m () j B ⬝ᵥ c j ())⁻¹) • m () j B, fun j B x => by rw [smul_dotProduct, smul_eq_mul]; ring⟩
  have np : ∀ j B v, n j B ⬝ᵥ p () j v ≤ 0 := fun j B v => by rw [hn]; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ((P j).nn B v)) (M0 j B).le
  -- the constants
  obtain ⟨D, D0, hD⟩ := fin_small (ι := {q : (Σ i, Φ i) × (Σ j, U j) // q.1.1 ≠ q.2.1}) (a := fun q => 1 - φ q.1.1.1 () ⬝ᵥ p () q.1.2.1 q.1.2.2) (b := fun q => n q.1.1.1 q.1.1.2 ⬝ᵥ p () q.1.2.1 q.1.2.2)
    fun q => sub_pos.2 (C.lt () _ _ q.2 _)
  have hD : ∀ i j, i ≠ j → ∀ B v, D * (n i B ⬝ᵥ p () j v) < 1 - φ i () ⬝ᵥ p () j v := fun i j k B v => hD ⟨(⟨i, B⟩, ⟨j, v⟩), k⟩
  have qp : 0 < 1 + τ * D := by positivity
  obtain ⟨k, hk⟩ : ∃ k, k = τ * D / (2 * (1 + τ * D)) := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk]; positivity
  have k1 : k < 1 := by rw [hk, div_lt_one (by positivity)]; nlinarith [mul_pos τ0 D0]
  have kD : τ * (D / 2 - k * D) = k := by
    have : k * (2 * (1 + τ * D)) = τ * D := by rw [hk]; field_simp
    linarith
  obtain ⟨e, e0, he⟩ := fin_small (ι := Σ j, U j) (a := fun _ => k) (b := fun q => ∑ f ∈ A, |f ⬝ᵥ p () q.1 q.2|) fun _ => k0
  have he : ∀ j v, e * ∑ f ∈ A, |f ⬝ᵥ p () j v| < k := fun j v => he ⟨j, v⟩
  -- the forms
  let sg : Finset (EV 4) → EV 4 → ℝ := fun T f => if f ∈ T then 1 else -1
  have sg1 : ∀ T f, |sg T f| = 1 := fun T f => by show |if f ∈ T then (1 : ℝ) else -1| = 1; split_ifs <;> simp
  let ψ1 : (Σ j, Φ j) → EV 4 := fun q => φ q.1 () + (D / 2) • n q.1 q.2
  let ψ2 : (Σ j, Φ j) → Finset (EV 4) → EV 4 := fun q T => (1 - k) • (φ q.1 () + D • n q.1 q.2) + e • ∑ f ∈ A, sg T f • f
  have v1 : ∀ q x, ψ1 q ⬝ᵥ x = φ q.1 () ⬝ᵥ x + D / 2 * (n q.1 q.2 ⬝ᵥ x) := fun q x => by
    show (φ q.1 () + (D / 2) • n q.1 q.2) ⬝ᵥ x = _; rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  have v2 : ∀ q T x, ψ2 q T ⬝ᵥ x = (1 - k) * (φ q.1 () ⬝ᵥ x + D * (n q.1 q.2 ⬝ᵥ x)) + e * ∑ f ∈ A, sg T f * (f ⬝ᵥ x) := fun q T x => by
    show ((1 - k) • (φ q.1 () + D • n q.1 q.2) + e • ∑ f ∈ A, sg T f • f) ⬝ᵥ x = _
    rw [add_dotProduct, smul_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
  have sle : ∀ T x f, sg T f * (f ⬝ᵥ x) ≤ |f ⬝ᵥ x| := fun T x f => (le_abs_self _).trans (by rw [abs_mul, sg1, one_mul])
  let Ψ : Finset (EV 4) := Finset.univ.image (fun j => φ j ()) ∪ Finset.univ.image ψ1 ∪ (Finset.univ ×ˢ A.powerset).image fun q => ψ2 q.1 q.2
  have mΨ : ∀ ψ, ψ ∈ Ψ ↔ (∃ j, φ j () = ψ) ∨ (∃ q, ψ1 q = ψ) ∨ ∃ q, ∃ T ⊆ A, ψ2 q T = ψ := fun ψ => by
    simp only [Ψ, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_powerset, Prod.exists, or_assoc]
  obtain ⟨j0⟩ : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  have ne : Ψ.Nonempty := ⟨φ j0 (), (mΨ _).2 (.inl ⟨j0, rfl⟩)⟩
  let h : EV 4 → ℝ := fun x => Ψ.sup' ne fun ψ => ψ ⬝ᵥ x
  have H1 : ∀ x, ∀ ψ ∈ Ψ, ψ ⬝ᵥ x ≤ h x := fun x ψ hψ => Finset.le_sup' (fun ψ => ψ ⬝ᵥ x) hψ
  have H2 : ∀ x, ∃ ψ ∈ Ψ, h x = ψ ⬝ᵥ x := fun x => Finset.exists_mem_eq_sup' ne _
  have hφ : ∀ x j, φ j () ⬝ᵥ x ≤ h x := fun x j => H1 x _ ((mΨ _).2 (.inl ⟨j, rfl⟩))
  have h1 : ∀ x j B, φ j () ⬝ᵥ x + D / 2 * (n j B ⬝ᵥ x) ≤ h x := fun x j B => by rw [← v1 ⟨j, B⟩]; exact H1 x _ ((mΨ _).2 (.inr (.inl ⟨_, rfl⟩)))
  -- the third kind with the right signs
  have h2 : ∀ x j B, (1 - k) * (φ j () ⬝ᵥ x + D * (n j B ⬝ᵥ x)) + e * ∑ f ∈ A, |f ⬝ᵥ x| ≤ h x := fun x j B => by
    have := H1 x _ ((mΨ _).2 (.inr (.inr ⟨⟨j, B⟩, A.filter (fun f => 0 ≤ f ⬝ᵥ x), Finset.filter_subset _ _, rfl⟩)))
    rw [v2] at this
    have s : ∑ f ∈ A, sg (A.filter fun f => 0 ≤ f ⬝ᵥ x) f * (f ⬝ᵥ x) = ∑ f ∈ A, |f ⬝ᵥ x| := Finset.sum_congr rfl fun f hf => by
      by_cases q : 0 ≤ f ⬝ᵥ x
      · show (if _ then (1 : ℝ) else -1) * _ = _
        rw [ite_eq_left (Finset.mem_filter.2 ⟨hf, q⟩), one_mul, abs_of_nonneg q]
      · show (if _ then (1 : ℝ) else -1) * _ = _
        rw [ite_eq_right (show ¬ f ∈ A.filter (fun f => 0 ≤ f ⬝ᵥ x) from fun r => q (Finset.mem_filter.1 r).2), abs_of_neg (not_le.1 q), neg_one_mul]
    rwa [s] at this
  -- all forms are at most 1 at the vertices
  have V : ∀ ψ ∈ Ψ, ∀ j v, ψ ⬝ᵥ p () j v ≤ 1 := fun ψ hψ j v => by
    have w1 : ∀ i, φ i () ⬝ᵥ p () j v ≤ 1 := fun i => by
      by_cases q : i = j
      · rw [q, C.one]
      · exact (C.lt () i j q v).le
    have w2 : ∀ i B, φ i () ⬝ᵥ p () j v + D * (n i B ⬝ᵥ p () j v) ≤ 1 := fun i B => by
      by_cases q : i = j
      · subst q; have := mul_nonpos_of_nonneg_of_nonpos D0.le (np i B v); linarith [w1 i]
      · linarith [hD i j q B v]
    rcases (mΨ ψ).1 hψ with ⟨i, rfl⟩ | ⟨⟨i, B⟩, rfl⟩ | ⟨⟨i, B⟩, T, -, rfl⟩
    · exact w1 i
    · rw [v1]; have := w1 i; have := w2 i B; dsimp only at *; linarith
    · rw [v2]
      have s : ∑ f ∈ A, sg T f * (f ⬝ᵥ p () j v) ≤ ∑ f ∈ A, |f ⬝ᵥ p () j v| := Finset.sum_le_sum fun f _ => sle T _ f
      have := mul_le_mul_of_nonneg_left s e0.le
      have := mul_le_mul_of_nonneg_left (w2 i B) (sub_pos.2 k1).le
      have := he j v
      dsimp only at *; linarith
  have Vc : ∀ j x, InC (p () j) x → h x ≤ φ j () ⬝ᵥ x := fun j x ⟨b, b0, hb⟩ => by
    obtain ⟨ψ, hψ, e⟩ := H2 x
    rw [e, hb, dotProduct_sum, dotProduct_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [dotProduct_smul, dotProduct_smul, C.one]
    exact mul_le_mul_of_nonneg_left (V ψ hψ j v) (b0 v)
  have H5 : ∀ j x, φ j () ⬝ᵥ x = h x ↔ InC (p () j) x := fun j x => by
    refine ⟨fun q => (P j).comp x fun B => ?_, fun q => le_antisymm (hφ x j) (Vc j x q)⟩
    have := h1 x j B
    have : n j B ⬝ᵥ x ≤ 0 := by by_contra r; have := mul_pos (half_pos D0) (not_le.1 r); linarith
    rw [hn, div_nonpos_iff] at this
    rcases this with ⟨-, r⟩ | ⟨r, -⟩
    · exact absurd (M0 j B) (not_lt.2 r)
    · linarith
  refine ⟨Ψ, h, H1, H2, fun x x0 => ?_, fun j => (mΨ _).2 (.inl ⟨j, rfl⟩), H5, fun ψ hψ nφ => ?_⟩
  · -- positive
    have s0 : ∑ j, a j () * (φ j () ⬝ᵥ x) = 0 := by
      have := congrArg (· ⬝ᵥ x) (C.az ())
      simpa only [sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] using this
    have s1 : ∑ j, a j () * (h x - φ j () ⬝ᵥ x) = h x := by
      simp only [mul_sub]; rw [Finset.sum_sub_distrib, s0, ← Finset.sum_mul, C.a1, one_mul, sub_zero]
    have nn : ∀ j ∈ Finset.univ, 0 ≤ a j () * (h x - φ j () ⬝ᵥ x) := fun j _ => mul_nonneg (C.a0 () j).le (sub_nonneg.2 (hφ x j))
    refine lt_of_le_of_ne (s1 ▸ Finset.sum_nonneg nn) fun q => x0 ?_
    have z := (Finset.sum_eq_zero_iff_of_nonneg nn).1 (s1.trans q.symm) j0 (Finset.mem_univ _)
    have z := sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_left (C.a0 () j0).ne')
    obtain ⟨b, b0, hb⟩ := (H5 j0 x).1 z.symm
    have : ∑ v, b v = 0 := by
      have r : φ j0 () ⬝ᵥ x = 0 := z.symm.trans q.symm
      rw [hb, dotProduct_sum] at r
      simpa only [dotProduct_smul, C.one, smul_eq_mul, mul_one] using r
    rw [hb]
    exact Finset.sum_eq_zero fun v _ => by rw [(Finset.sum_eq_zero_iff_of_nonneg fun v _ => b0 v).1 this v (Finset.mem_univ v), zero_smul]
  rcases (mΨ ψ).1 hψ with ⟨j, q⟩ | ⟨⟨j, B⟩, rfl⟩ | ⟨⟨j, B⟩, T, -, rfl⟩
  · exact absurd q.symm (nφ j)
  · refine .inl ⟨j, B, fun x hx => ?_⟩
    rw [v1] at hx
    have hx : φ j () ⬝ᵥ x + D / 2 * (n j B ⬝ᵥ x) = h x := hx
    obtain ⟨t, ht⟩ : ∃ t, t = n j B ⬝ᵥ x := ⟨_, rfl⟩
    have t0 : 0 ≤ t := by
      by_contra r; have := mul_neg_of_pos_of_neg (half_pos D0) (not_le.1 r); rw [ht] at this; linarith [hφ x j]
    have tm : ∀ B', n j B' ⬝ᵥ x ≤ t := fun B' => by
      have := h1 x j B'; rw [← hx, ← ht] at this
      exact le_of_mul_le_mul_left (by linarith) (half_pos D0)
    have tφ : t ≤ τ * (φ j () ⬝ᵥ x) := by
      have r := h2 x j B
      have : 0 ≤ e * ∑ f ∈ A, |f ⬝ᵥ x| := mul_nonneg e0.le (Finset.sum_nonneg fun f _ => abs_nonneg _)
      rw [← hx, ← ht] at r
      have r1 : (D / 2 - k * D) * t ≤ k * (φ j () ⬝ᵥ x) := by linarith
      have r2 := mul_le_mul_of_nonneg_left r1 τ0.le
      rw [← mul_assoc, kD] at r2
      exact le_of_mul_le_mul_left (by linarith) k0
    -- the point on the facet B
    have ym : ∀ B', m () j B' ⬝ᵥ (x + t • c j ()) = (t - n j B' ⬝ᵥ x) * (m () j B' ⬝ᵥ c j ()) := fun B' => by
      have := (M0 j B').ne'
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hn]; field_simp; ring
    obtain ⟨b, b0, hb⟩ := (P j).comp (x + t • c j ()) fun B' => by rw [ym]; exact mul_nonneg (sub_nonneg.2 (tm B')) (M0 j B').le
    have bz : ∀ v, b v ≠ 0 → Z j B v := fun v bv => by
      have s : ∑ v, b v * (m () j B ⬝ᵥ p () j v) = 0 := by
        have r := ym B
        rw [← ht, sub_self, zero_mul, hb, dotProduct_sum] at r
        simpa only [dotProduct_smul, smul_eq_mul] using r
      exact (tb j B v).1 ((mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun v _ => mul_nonneg (b0 v) ((P j).nn B v)).1 s v (Finset.mem_univ v))).resolve_left bv)
    have sb : ∑ v, b v = φ j () ⬝ᵥ x + t := by
      have r := congrArg (φ j () ⬝ᵥ ·) hb
      simp only [dotProduct_add, dotProduct_smul, dotProduct_sum, C.one, C.oc, smul_eq_mul, mul_one] at r
      exact r.symm
    have τ1 : 0 < 1 + τ := by linarith
    refine ⟨τ / (1 + τ) * (∑ v, b v) - t, fun v => b v / (1 + τ), ?_, fun v => div_nonneg (b0 v) τ1.le, fun v q => bz v fun r => q (by show b v / (1 + τ) = 0; rw [r, zero_div]), ?_⟩
    · rw [sb, sub_nonneg, div_mul_eq_mul_div, le_div_iff₀ τ1]; linarith
    · have w : ∀ v, (b v / (1 + τ)) • hc p c (1 + τ) () j v = b v • p () j v - (b v * (τ / (1 + τ))) • c j () := fun v => by
        unfold hc
        have e1 : b v * (τ / (1 + τ)) = b v / (1 + τ) * τ := by ring
        obtain ⟨β, hβ⟩ : ∃ β, β = b v / (1 + τ) := ⟨_, rfl⟩
        have e2 : b v = β * (1 + τ) := by rw [hβ, div_mul_cancel₀ _ τ1.ne']
        rw [e1, ← hβ, e2]
        module
      rw [Finset.sum_congr rfl fun v _ => w v, Finset.sum_sub_distrib, ← hb, ← Finset.sum_smul, ← Finset.sum_mul]
      module
  · refine .inr fun f hf => ?_
    have key : ∀ x, ψ2 ⟨j, B⟩ T ⬝ᵥ x = h x → sg T f * (f ⬝ᵥ x) = |f ⬝ᵥ x| := fun x hx => by
      have r := h2 x j B
      rw [← hx, v2] at r
      have r1 : ∑ f ∈ A, |f ⬝ᵥ x| ≤ ∑ f ∈ A, sg T f * (f ⬝ᵥ x) := le_of_mul_le_mul_left (by dsimp only at r; linarith) e0
      exact (Finset.sum_eq_sum_iff_of_le fun f _ => sle T x f).1 (le_antisymm (Finset.sum_le_sum fun f _ => sle T x f) r1) f hf
    by_cases q : f ∈ T
    · refine .inl fun x hx => ?_
      have := key x hx
      rw [show sg T f = 1 from ite_eq_left q, one_mul] at this
      rw [this]; exact abs_nonneg _
    · refine .inr fun x hx => ?_
      have := key x hx
      rw [show sg T f = -1 from ite_eq_right q, neg_one_mul] at this
      have := abs_nonneg (f ⬝ᵥ x); linarith

end PT4.Jq
