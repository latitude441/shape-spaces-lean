/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.TriangleSlab
public import Library.FacetsJointCompact.RoadDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Lemma (T) of the hand road: triangles.
b_A = the mean of the vertices of A, w_A = b_A + e (b_A - c), e a small constant: L <= l_A(b_C) for A /= C, l_A(c) <= 1/M, e <= L M/2 give the conditions of `Bey`. K = the hull of the x_v, w_A, with the factor d = (1 + eps)/(1 + e) > 1 at the centre c. The slab is the slab after the linear map (t, z) -> (t/d, z - t (d - 1)/d c), with the factor d at the end K. The form (s, n) gets the value d s + (d - 1) n(c) at (1, 0), which is > 0 for all facets but the ends. The vertex w_A goes to c + (1 + eps)(b_A - c); x_v goes to c + (1 + eps)(x_v/(1 + e) + c e/(1 + e) - c).

Notes on the statements. All facets of D are divided, also those that are triangles. No cited theorem.

=== STATEMENTS
* triStep, lowb : Lemma (T) of the hand road: triangles.
-/

/-! # Facets joint compact: triangles

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.JqT

open PT4.Dm PT4.Jc PT4.Jp PT4.Fp PT4.Fdm PT4.Jq

open PT4.Jl (up up_dot up_add up_smul up_inj up_eta Rdg tb T0 Tb Te Tb_dot T0_up Tb_up pol_lin pol_scale CV Fam SlabD cls_zero cls_one)

theorem lowb {S ι : Type} [TopologicalSpace S] [CompactSpace S] [Finite ι] (f : ι → S → ℝ) (hf : ∀ i, Continuous (f i)) (h0 : ∀ i y, 0 < f i y) : ∃ L : ℝ, 0 < L ∧ ∀ i y, L ≤ f i y := by
  classical
  have := Fintype.ofFinite ι
  have ex : ∀ i, ∃ d : ℝ, 0 < d ∧ ∀ y, d ≤ f i y := fun i => by
    by_cases ne : Nonempty S
    · obtain ⟨y0, -, h⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := S)) (hf i).continuousOn
      exact ⟨f i y0, h0 i y0, fun y => h (Set.mem_univ y)⟩
    · exact ⟨1, one_pos, fun y => (ne ⟨y⟩).elim⟩
  choose d d0 hd using ex
  have p : ∀ i, 0 < (d i)⁻¹ := fun i => inv_pos.2 (d0 i)
  have s0 : 0 < 1 + ∑ i, (d i)⁻¹ := by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (p i).le; linarith
  refine ⟨(1 + ∑ i, (d i)⁻¹)⁻¹, inv_pos.2 s0, fun i y => le_trans ?_ (hd i y)⟩
  rw [inv_le_comm₀ s0 (d0 i)]
  have := Finset.single_le_sum (f := fun i => (d i)⁻¹) (fun i _ => (p i).le) (Finset.mem_univ i)
  linarith

/-- the map z -> d z - (d - 1) phi(z) c, the homothety with the centre c on the hyperplane phi = 1 -/
noncomputable def hE {d : ℝ} (d0 : d ≠ 0) (φ c : EV 4) (hc : φ ⬝ᵥ c = 1) : EV 4 ≃ₗ[ℝ] EV 4 where
  toFun z := d • z - ((d - 1) * (φ ⬝ᵥ z)) • c
  map_add' z z' := by rw [dotProduct_add]; module
  map_smul' r z := by rw [dotProduct_smul, RingHom.id_apply, smul_eq_mul]; module
  invFun z := d⁻¹ • (z + ((d - 1) * (φ ⬝ᵥ z)) • c)
  left_inv z := by
    show d⁻¹ • ((d • z - ((d - 1) * (φ ⬝ᵥ z)) • c) + ((d - 1) * (φ ⬝ᵥ (d • z - ((d - 1) * (φ ⬝ᵥ z)) • c))) • c) = z
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, hc, smul_eq_mul, smul_eq_mul, show d * (φ ⬝ᵥ z) - (d - 1) * (φ ⬝ᵥ z) * 1 = φ ⬝ᵥ z by ring, sub_add_cancel, smul_smul, inv_mul_cancel₀ d0, one_smul]
  right_inv z := by
    show d • (d⁻¹ • (z + ((d - 1) * (φ ⬝ᵥ z)) • c)) - ((d - 1) * (φ ⬝ᵥ (d⁻¹ • (z + ((d - 1) * (φ ⬝ᵥ z)) • c)))) • c = z
    rw [dotProduct_smul, dotProduct_add, dotProduct_smul, hc, smul_eq_mul, smul_eq_mul, show d⁻¹ * (φ ⬝ᵥ z + (d - 1) * (φ ⬝ᵥ z) * 1) = (d⁻¹ * d) * (φ ⬝ᵥ z) by ring, smul_smul, mul_inv_cancel₀ d0, inv_mul_cancel₀ d0, one_smul, one_mul, add_sub_cancel_right]

/-- the map of the forms -/
noncomputable def hB (d : ℝ) (φ c : EV 4) (p : EV 4) : EV 4 := d⁻¹ • (p + ((d - 1) * (p ⬝ᵥ c)) • φ)

theorem hB_dot {d : ℝ} (d0 : d ≠ 0) {φ c : EV 4} (hc : φ ⬝ᵥ c = 1) (p q : EV 4) : hB d φ c p ⬝ᵥ hE d0 φ c hc q = p ⬝ᵥ q := by
  show (d⁻¹ • (p + ((d - 1) * (p ⬝ᵥ c)) • φ)) ⬝ᵥ (d • q - ((d - 1) * (φ ⬝ᵥ q)) • c) = p ⬝ᵥ q
  simp only [smul_dotProduct, add_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul, hc]
  field_simp; ring

/-- **LEMMA (T)**, word for word -/
theorem triStep : TriStep := by
  classical
  intro S _ _ _ nS V Φ _ _ x l Z φ c P hφ hc h1 hc1 inn ε ε0
  have hF := PT4.Jl.cont_cls S
  have k0 : ∀ r : ℝ, (fun _ : S => r) ∈ Cn S := fun r => continuous_const
  obtain ⟨y0⟩ := id nS
  -- the centres of the facets
  have ex : ∀ A, ∃ q : V → ℝ, (∀ v, 0 ≤ q v) ∧ ∑ v, q v = 1 ∧ ∀ v, q v ≠ 0 ↔ Z A v := fun A => by
    obtain ⟨v0, hv0⟩ := fac_vtx (by norm_num) (P.pol y0) A
    have n0 : 0 < ∑ v, if Z A v then (1 : ℝ) else 0 := Finset.sum_pos' (fun v _ => by split_ifs <;> norm_num) ⟨v0, Finset.mem_univ _, by rw [if_pos ((P.tab _ _ _).1 hv0)]; exact one_pos⟩
    refine ⟨fun v => (∑ v, if Z A v then (1 : ℝ) else 0)⁻¹ * if Z A v then 1 else 0, fun v => mul_nonneg (inv_pos.2 n0).le (by split_ifs <;> norm_num), by rw [← Finset.mul_sum, inv_mul_cancel₀ n0.ne'], fun v => ?_⟩
    by_cases h : Z A v
    · refine iff_of_true ?_ h
      show _ * (if Z A v then (1 : ℝ) else 0) ≠ 0
      rw [if_pos h, mul_one]; exact inv_ne_zero n0.ne'
    · simp [h]
  choose q q0 q1 qz using ex
  let b : S → Φ → EV 4 := fun y A => ∑ v, q A v • x y v
  have br : ∀ A, CV (Cn S) fun y => b y A := fun A => PT4.Jl.CV.sum hF fun v => PT4.Jl.CV.smul hF (k0 _) (P.xr v)
  have bd : ∀ y A n, n ⬝ᵥ b y A = ∑ v, q A v * (n ⬝ᵥ x y v) := fun y A n => by simp only [b]; rw [dotProduct_sum]; exact Finset.sum_congr rfl fun v _ => by rw [dotProduct_smul, smul_eq_mul]
  have b1 : ∀ y A, φ y ⬝ᵥ b y A = 1 := fun y A => by rw [bd]; simp only [h1, mul_one, q1]
  have b0 : ∀ y A, l y A ⬝ᵥ b y A = 0 := fun y A => by
    rw [bd]; refine Finset.sum_eq_zero fun v _ => ?_
    by_cases h : Z A v
    · rw [(P.tab y A v).2 h, mul_zero]
    · rw [not_not.1 (mt (qz A v).1 h), zero_mul]
  have bp : ∀ y A C, A ≠ C → 0 < l y A ⬝ᵥ b y C := fun y A C n => by
    obtain ⟨v, hv, hv'⟩ : ∃ v, l y C ⬝ᵥ x y v = 0 ∧ l y A ⬝ᵥ x y v ≠ 0 := by by_contra k; push Not at k; exact n (PT4.Jl.sub_eq (P.pol y) k)
    rw [bd]
    exact Finset.sum_pos' (fun v _ => mul_nonneg (q0 C v) ((P.pol y).nn A v)) ⟨v, Finset.mem_univ v, mul_pos (lt_of_le_of_ne (q0 C v) ((qz C v).2 ((P.tab y C v).1 hv)).symm) (PT4.Jl.pol_pos (P.pol y) hv')⟩
  -- the constants
  obtain ⟨L, L0, hL⟩ := lowb (ι := {p : Φ × Φ // p.1 ≠ p.2}) (fun p y => l y p.1.1 ⬝ᵥ b y p.1.2) (fun p => PT4.Jl.CV.dot hF (P.lr _) (br _)) fun p y => bp y _ _ p.2
  obtain ⟨M, M0, hM⟩ := lowb (ι := Φ) (fun A y => (l y A ⬝ᵥ c y)⁻¹) (fun A => hF.inv _ (PT4.Jl.CV.dot hF (P.lr A) hc) fun y => (inn y A).ne') fun A y => inv_pos.2 (inn y A)
  have hM' : ∀ A y, M * (l y A ⬝ᵥ c y) ≤ 1 := fun A y => by
    have := mul_le_mul_of_nonneg_right (hM A y) (inn y A).le
    rwa [inv_mul_cancel₀ (inn y A).ne'] at this
  set e : ℝ := min (ε / 2) (L * M / 2) with he
  have e0 : 0 < e := lt_min (by linarith) (by positivity)
  have e1 : e < ε := (min_le_left _ _).trans_lt (by linarith)
  have e2 : ∀ A y, e * (l y A ⬝ᵥ c y) ≤ L / 2 := fun A y => by
    have a := mul_le_mul_of_nonneg_right (min_le_right (ε / 2) (L * M / 2)) (inn y A).le
    have b := mul_le_mul_of_nonneg_left (hM' A y) (by linarith : 0 ≤ L / 2)
    rw [← he] at a; nlinarith
  let w : S → Φ → EV 4 := fun y A => (1 + e) • b y A - e • c y
  have wr : ∀ A, CV (Cn S) fun y => w y A := fun A => PT4.Jl.CV.sub hF (PT4.Jl.CV.smul hF (k0 _) (br A)) (PT4.Jl.CV.smul hF (k0 _) hc)
  have wd : ∀ y A n, n ⬝ᵥ w y A = (1 + e) * (n ⬝ᵥ b y A) - e * (n ⬝ᵥ c y) := fun y A n => by simp only [w]; rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have wA : ∀ y A, l y A ⬝ᵥ w y A = -(e * (l y A ⬝ᵥ c y)) := fun y A => by rw [wd, b0]; ring
  have wC : ∀ y A C, A ≠ C → L / 2 < l y A ⬝ᵥ w y C := fun y A C n => by
    rw [wd]; have a := hL ⟨(A, C), n⟩ y; simp only at a; have b := e2 A y; nlinarith [mul_pos e0 (L0.trans_le a)]
  have H : ∀ y, Bey (x y) (l y) Z (w y) (φ y) := fun y =>
    ⟨P.pol y, P.tab y, h1 y, fun A => by rw [wd, b1, hc1]; ring, fun A => by rw [wA]; exact neg_neg_of_pos (mul_pos e0 (inn y A)), fun A C n => (by linarith : (0 : ℝ) < L / 2).trans (wC y A C n), fun A C n => by
      rw [wA, wA, neg_mul_neg]
      exact (mul_le_mul (e2 A y) (e2 C y) (mul_pos e0 (inn y C)).le (by linarith)).trans_lt (mul_lt_mul'' (wC y A C n) (wC y C A n.symm) (by linarith) (by linarith))⟩
  set d : ℝ := (1 + ε) / (1 + e) with hd
  have d1 : 1 < d := (one_lt_div (by linarith)).2 (by linarith)
  have d0 : d ≠ 0 := by linarith
  have de : d * (1 + e) = 1 + ε := div_mul_cancel₀ _ (by linarith)
  have : Fintype (Rg Z) := Fintype.ofFinite _
  have Lc : ∀ y (p : Rg Z), 0 < kL Z (l y) (w y) p ⬝ᵥ c y := fun y p => by
    rw [kd]; exact add_pos (mul_pos (neg_pos.2 ((H y).ng _)) (inn y _)) (mul_pos ((H y).ps _ _ p.2.1) (inn y _))
  have Lr : ∀ p : Rg Z, CV (Cn S) fun y => kL Z (l y) (w y) p := fun p =>
    PT4.Jl.CV.add hF (PT4.Jl.CV.smul hF (PT4.Jl.cls_neg hF (PT4.Jl.CV.dot hF (P.lr _) (wr _))) (P.lr _)) (PT4.Jl.CV.smul hF (PT4.Jl.CV.dot hF (P.lr _) (wr _)) (P.lr _))
  have Xr : ∀ u, CV (Cn S) fun y => kX (x y) (w y) u := by rintro (v | A); exacts [P.xr v, wr A]
  let k : S → V ⊕ Φ → EV 4 := fun y u => hE d0 (φ y) (c y) (hc1 y) (kX (x y) (w y) u)
  have ke : ∀ y u, k y u = d • kX (x y) (w y) u - (d - 1) • c y := fun y u => by
    show d • kX (x y) (w y) u - ((d - 1) * (φ y ⬝ᵥ kX (x y) (w y) u)) • c y = _
    rw [(H y).kph, mul_one]
  have kr : ∀ u, CV (Cn S) fun y => k y u := fun u => by simp only [ke]; exact PT4.Jl.CV.sub hF (PT4.Jl.CV.smul hF (k0 _) (Xr u)) (PT4.Jl.CV.smul hF (k0 _) hc)
  have kp : ∀ y u, φ y ⬝ᵥ k y u = 1 := fun y u => by rw [ke, dotProduct_sub, dotProduct_smul, dotProduct_smul, (H y).kph, hc1, smul_eq_mul, smul_eq_mul]; ring
  -- the slab
  let c' : S → EV 4 := fun y => (-((d - 1) / d)) • c y
  have cr : CV (Cn S) c' := PT4.Jl.CV.smul hF (k0 _) hc
  have tk : ∀ y, d * (d⁻¹ - (0 : EV 4) ⬝ᵥ c' y) = 1 := fun y => by rw [zero_dotProduct, sub_zero, mul_inv_cancel₀ d0]
  have tB : ∀ y (p r : EV 5), Tb d 0 (c' y) p ⬝ᵥ T0 d⁻¹ 0 (c' y) r = p ⬝ᵥ r := fun y => Tb_dot (tk y)
  let κ : V ⊕ (V ⊕ Φ) → ℝ := Sum.elim (fun _ => 1) fun _ => d
  let α : Bool ⊕ (Φ ⊕ Rg Z) → ℝ := Sum.elim (fun b => cond b 1 d⁻¹) fun _ => 1
  have κ0 : ∀ u, 0 < κ u := by rintro (u | u); exacts [one_pos, by show 0 < d; linarith]
  have α0 : ∀ f, 0 < α f := by rintro ((_ | _) | f); exacts [by show 0 < d⁻¹; exact inv_pos.2 (by linarith), one_pos, one_pos]
  let X : S → V ⊕ (V ⊕ Φ) → EV 5 := fun y u => κ u • T0 d⁻¹ 0 (c' y) (sX (x y) (w y) u)
  let Λ : S → Bool ⊕ (Φ ⊕ Rg Z) → EV 5 := fun y f => α f • Tb d 0 (c' y) (sL Z (l y) (w y) (φ y) f)
  have sXr : ∀ u, CV (Cn S) fun y => sX (x y) (w y) u := by rintro (v | u); exacts [PT4.Jl.CV.up (k0 0) (P.xr v), PT4.Jl.CV.up (k0 1) (Xr u)]
  have sLr : ∀ f, CV (Cn S) fun y => sL Z (l y) (w y) (φ y) f := by
    rintro ((_ | _) | A | p)
    exacts [PT4.Jl.CV.up (k0 1) (PT4.Jl.CV.zero hF), PT4.Jl.CV.up (k0 (-1)) hφ, PT4.Jl.CV.up (PT4.Jl.cls_neg hF (PT4.Jl.CV.dot hF (P.lr _) (wr _))) (P.lr _), PT4.Jl.CV.up (k0 0) (Lr p)]
  have fam : Fam (Cn S) X Λ (sT Z) := ⟨fun y => pol_scale (pol_lin (H y).spol (Te _ _ _ _ (tk y)) _ (tB y)) κ0 α0, fun y f u => by
      show (α f • _) ⬝ᵥ (κ u • _) = 0 ↔ _
      rw [smul_dotProduct, dotProduct_smul, tB, smul_eq_mul, smul_eq_mul, mul_eq_zero, mul_eq_zero, or_iff_right (α0 f).ne', or_iff_right (κ0 u).ne']
      exact ((H y).sval f u).2,
    fun u => PT4.Jl.CV.smul hF (k0 _) (PT4.Jl.CV.T0 hF (k0 _) (PT4.Jl.CV.zero hF) cr (sXr u)), fun f => PT4.Jl.CV.smul hF (k0 _) (PT4.Jl.CV.Tb hF (k0 _) (PT4.Jl.CV.zero hF) cr (sLr f))⟩
  have tb0 : ∀ y s n, Tb d 0 (c' y) (up s n) = up (d * s + (d - 1) * (n ⬝ᵥ c y)) n := fun y s n => by
    rw [Tb_up, smul_zero, sub_zero]; congr 1
    simp only [c']; rw [dotProduct_smul, smul_eq_mul]; field_simp; ring
  refine ⟨V ⊕ Φ, Rg Z, inferInstance, inferInstance, k, fun y p => hB d (φ y) (c y) (kL Z (l y) (w y) p), kT Z,
    ⟨fun y => pol_lin (H y).kpol (hE d0 (φ y) (c y) (hc1 y)) _ (hB_dot d0 (hc1 y)), fun y p u => by rw [hB_dot]; exact ((H y).kval p u).2, kr, fun p => PT4.Jl.CV.smul hF (k0 _) (PT4.Jl.CV.add hF (Lr p) (PT4.Jl.CV.smul hF (hF.mul _ (k0 _) _ (PT4.Jl.CV.dot hF (Lr p) hc)) hφ))⟩, fun p => ?_, kp, fun y p => ?_,
    ⟨V ⊕ (V ⊕ Φ), Bool ⊕ (Φ ⊕ Rg Z), inferInstance, inferInstance, X, Λ, sT Z, Sum.inl, Sum.inr, .inl false, .inl true, ⟨fam, fun y v => ?_, fun y u => ?_, fun y => ?_, fun y => ?_, ?_, ?_, by simp, fun v h => h, Sum.inl_injective, Sum.inr_injective⟩, fun y f n n' => ?_⟩, fun y u => ?_⟩
  · -- triangles
    obtain ⟨a, a', n, h⟩ := edge2 (P.pol y0) (P.tab y0) (h1 y0) p.2
    refine Set.ncard_eq_three.2 ⟨.inl a, .inl a', .inr p.1.1, by simpa using n, by simp, by simp, Set.ext ?_⟩
    rintro (v | C)
    · show (Z p.1.1 v ∧ Z p.1.2 v) ↔ _; rw [h v]; simp
    · show C = p.1.1 ↔ _; simp
  · have : hB d (φ y) (c y) (kL Z (l y) (w y) p) ⬝ᵥ c y = kL Z (l y) (w y) p ⬝ᵥ c y := by
      simp only [hB, smul_dotProduct, add_dotProduct, smul_eq_mul, hc1]; field_simp; ring
    rw [this]; exact Lc y p
  · show (1 : ℝ) • T0 d⁻¹ 0 (c' y) (up 0 (x y v)) = _
    rw [T0_up]; simp
  · show d • T0 d⁻¹ 0 (c' y) (up 1 (kX (x y) (w y) u)) = _
    rw [T0_up, up_smul, kp, ke]; congr 1
    · rw [zero_dotProduct, mul_one, add_zero, mul_inv_cancel₀ d0]
    · simp only [c']; rw [one_smul, smul_add, smul_smul, show d * -((d - 1) / d) = -(d - 1) by field_simp]; module
  · show d⁻¹ • Tb d 0 (c' y) (up 1 0) = _
    rw [tb0, up_smul, zero_dotProduct, mul_zero, mul_one, add_zero, inv_mul_cancel₀ d0, smul_zero]
  · show (1 : ℝ) • Tb d 0 (c' y) (up (-1) (φ y)) = _
    rw [tb0, one_smul, hc1]; congr 1; ring
  · rintro (v | u)
    · exact iff_of_true trivial ⟨v, rfl⟩
    · exact iff_of_false id (by simp)
  · rintro (v | u)
    · exact iff_of_false id (by simp)
    · exact iff_of_true trivial ⟨u, rfl⟩
  · rcases f with (_ | _) | A | p
    · exact (n rfl).elim
    · exact (n' rfl).elim
    · show 0 < ((1 : ℝ) • Tb d 0 (c' y) (up (-(l y A ⬝ᵥ w y A)) (l y A))) ⬝ᵥ up 1 0
      rw [tb0, one_smul, up_dot, dotProduct_zero, mul_one, add_zero]
      exact add_pos (mul_pos (by linarith) (neg_pos.2 ((H y).ng A))) (mul_pos (by linarith) (inn y A))
    · show 0 < ((1 : ℝ) • Tb d 0 (c' y) (up 0 (kL Z (l y) (w y) p))) ⬝ᵥ up 1 0
      rw [tb0, one_smul, up_dot, dotProduct_zero, mul_one, add_zero, mul_zero, zero_add]
      exact mul_pos (by linarith) (Lc y p)
  · -- the vertices of K are in the hull of D with the factor 1 + ε
    rcases u with v | A
    · obtain ⟨β, β0, hβ⟩ := (P.pol y).comp (c y) fun A => (inn y A).le
      have β1 : ∑ v, β v = 1 := by
        have := hc1 y; rw [hβ, dotProduct_sum] at this
        rw [← this]; exact Finset.sum_congr rfl fun v _ => by rw [dotProduct_smul, h1, smul_eq_mul, mul_one]
      refine ⟨fun u => (1 + e)⁻¹ * (Pi.single v 1 : V → ℝ) u + e * (1 + e)⁻¹ * β u, fun u => add_nonneg (mul_nonneg (by positivity) ?_) (mul_nonneg (by positivity) (β0 u)), ?_, ?_⟩
      · by_cases h : u = v
        · subst h; rw [Pi.single_eq_same]; exact zero_le_one
        · rw [Pi.single_eq_of_ne h]
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, β1, Finset.sum_pi_single']
        simp only [Finset.mem_univ, ite_true]; field_simp
      · have s : ∑ u, ((1 + e)⁻¹ * (Pi.single v 1 : V → ℝ) u + e * (1 + e)⁻¹ * β u) • x y u = (1 + e)⁻¹ • x y v + (e * (1 + e)⁻¹) • c y := by
          simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
          rw [← hβ, Finset.sum_eq_single v (fun u _ h => by rw [Pi.single_eq_of_ne h, zero_smul]) fun h => (h (Finset.mem_univ v)).elim, Pi.single_eq_same, one_smul]
        rw [s, ke]
        show d • x y v - (d - 1) • c y = _
        have a1 : d = (1 + ε) * (1 + e)⁻¹ := by rw [hd, div_eq_mul_inv]
        have a2 : d - 1 = -(1 + (1 + ε) * (e * (1 + e)⁻¹) - (1 + ε)) := by rw [a1]; field_simp; ring
        rw [a2, a1]; module
    · refine ⟨q A, q0 A, q1 A, ?_⟩
      rw [ke]
      show d • ((1 + e) • b y A - e • c y) - (d - 1) • c y = c y + (1 + ε) • (b y A - c y)
      have a1 : d * e + (d - 1) = ε := by linarith [de]
      calc _ = (d * (1 + e)) • b y A - (d * e + (d - 1)) • c y := by module
        _ = _ := by rw [de, a1]; module

end PT4.JqT
