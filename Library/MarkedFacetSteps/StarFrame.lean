/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyDim.Good
public import Library.FacetFamilyDim.State

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
good_near. A family at distance < ε/2 from the second star is at distance < ε/2 + ε/2 from σ, so it is served.

good_image. Carry the family back by the inverse bijection and the inverse factors, take the hosts, and carry them forward; matrices and factors are rational and do not depend on y, so regular coordinates stay regular.

corner_many. (Library, `tab_open`.) Start with a^r = (10 - x_r, 1 + x_r^2, 1, .., 1) with different numbers x_r in (0,1]; at z = (2 x_r, 1, .., 1) the vector a^r alone gives the least value, so each inequality gives a facet, also after a small change. The conditions for a simple T and for (B) are that finitely many determinants, not identically 0, do not vanish; they hold on an open dense set. So the lists with all properties contain a non-empty open set, and this contains a rational list. No induction on R is needed.

frame_bracket. Modulo the span of the H_s the form E^r is -ε(1 + κ η_r θ). So [E^r, E^r'] = ε² κ (η_r' - η_r) det(H_1, .., H_D, 1, θ), and the last determinant is not 0, because 1 and θ are independent on the line through v and w.

frame_cross. Put the brackets λ(η_r' - η_r) with η_1 = 0, η_2 = 1, η_3 = 2 into the quotient; η_r ≥ 3, so no denominator is 0.

frame_eigen. Let A E^r = μ_r E^r and A H_s = c_s H_s. By η = 0, 1, 2 we have E^1 - 2E^2 + E^3 = Σ_s d_s H_s with d_s = a^1_s - 2a^2_s + a^3_s ≠ 0 by (B). Apply A and compare the values at v and at w: μ_1 = μ_2 = μ_3 =: μ. Compare the coefficients at H_s: c_s = μ. So A is μ at H_1..H_D, E^1, E^2, hence at 1 and θ, and these forms span E*. (The paper argues with A - μ on the plane E*/Q; the determinant is the same.)

Definitions. `GoodWith`: The star (h0; p0) is good with the number ε (definition before Theorem thm:host). `CornerOK`: (A) and (B) of st:corner for the vectors a^r, r in Fin 3 + μ (the first three are a^1, a^2, a^3): positive entries; T = {z ≥ 0, ⟨a^r,z⟩ ≥ 1} is simple, that is, at each of its points the linear parts of the tight inequalities are linearly independent; for each of the D + R inequalities some point of T has only this one tight, so it gives a facet; and (B). `EdgeForms`: The forms at an edge l = {v, w}: H_1..H_D are independent and 0 on l, S is the form 1, θ is 0 at v and 1 at w. `eta`: The numbers η_1 = 0, η_2 = 1, η_3 = 2, η_(3+m) = 3 + (u_m + 1)/2 of (4.4). `cut`: The cuts E^r = Σ_s a^r_s H_s - ε (1 + κ η_r θ) of (4.5). `brk`: [p, p'] = det(H_1, .., H_D, p, p').

=== STATEMENTS
* star_map : The image of a star under a linear bijection and positive factors is a star
* EdgeForms.li : H_1..H_D, 1, θ are independent
* EdgeForms.span : Each form is a combination of H_1..H_D, 1, θ
-/

/-! # Marked facet steps: star frame

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PLM3

open PT4.Dm PT4.Fp PT4.Fdm

open PT4.Pa (eqm eqm_apply)

open PT4.Fa (qr RQ rq_rat)

/-! ## st:goodopen -/
/-- the star (h0; p0) is good with the number ε (definition before Theorem thm:host) -/
def GoodWith {m : ℕ} {I : Type} [Fintype I] (ε : ℝ) (h0 : EV m) (p0 : I → EV m) : Prop :=
  Star h0 p0 ∧ 0 < ε ∧ ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → ∀ (N : ℕ) (h : Basic E H → EV m) (p : Basic E H → I → EV m),
    (∀ a, Reg E H fun y => h y a) → (∀ e a, Reg E H fun y => p y e a) → (∀ y a, |h y a - h0 a| < ε) → (∀ y e a, |p y e a - p0 e a| < ε) → FServedR E H N h p

theorem good_iff {m : ℕ} {I : Type} [Fintype I] {h0 : EV m} {p0 : I → EV m} : FGoodStarR h0 p0 ↔ ∃ ε, GoodWith ε h0 p0 :=
  ⟨fun ⟨S, ε, e, H⟩ => ⟨ε, S, e, H⟩, fun ⟨ε, S, e, H⟩ => ⟨S, ε, e, H⟩⟩

/-- SOURCE. st:goodopen, first sentence: if σ is good with the number ε, each star whose coefficients differ by less than ε/2 from those of σ is good.
HAND PROOF. A family at distance < ε/2 from the second star is at distance < ε/2 + ε/2 from σ, so it is served.
FIDELITY. Same statement; it also says that ε/2 serves for the second star. -/
theorem good_near {m : ℕ} {I : Type} [Fintype I] {ε : ℝ} {h0 h : EV m} {p0 p : I → EV m} (G : GoodWith ε h0 p0) (S : Star h p)
    (hh : ∀ a, |h a - h0 a| < ε / 2) (hp : ∀ e a, |p e a - p0 e a| < ε / 2) : GoodWith (ε / 2) h p := by
  obtain ⟨-, ε0, H⟩ := G
  have tri : ∀ x y z : ℝ, |x - y| < ε / 2 → |y - z| < ε / 2 → |x - z| < ε := fun x y z h1 h2 => by
    rw [abs_lt] at *; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  exact ⟨S, half_pos ε0, fun s _ E H' hne N hj pj ah ap nh np => H s E H' hne N hj pj ah ap (fun y a => tri _ _ _ (nh y a) (hh a)) fun y e a => tri _ _ _ (np y e a) (hp e a)⟩

/-- the image of a star under a linear bijection and positive factors is a star -/
theorem star_map {m : ℕ} {I : Type} [Fintype I] {h h' : EV m} {p p' : I → EV m} (S : Star h p) (T : EV m ≃ₗ[ℝ] EV m) {a : ℝ} {b : I → ℝ} (a0 : 0 < a) (b0 : ∀ e, 0 < b e)
    (hh : ∀ y, h' ⬝ᵥ T y = a * (h ⬝ᵥ y)) (hp : ∀ e y, p' e ⬝ᵥ T y = b e * (p e ⬝ᵥ y)) : Star h' p' := by
  have hh' : ∀ y, h' ⬝ᵥ y = a * (h ⬝ᵥ T.symm y) := fun y => by rw [← hh, LinearEquiv.apply_symm_apply]
  have hp' : ∀ e y, p' e ⬝ᵥ y = b e * (p e ⬝ᵥ T.symm y) := fun e y => by rw [← hp, LinearEquiv.apply_symm_apply]
  have z1 : ∀ y, h' ⬝ᵥ y = 0 → h ⬝ᵥ T.symm y = 0 := fun y k => by rw [hh'] at k; exact (mul_eq_zero.1 k).resolve_left a0.ne'
  refine ⟨fun y k1 k2 => ?_, fun y y0 k1 k2 α c hc e => ?_, fun e => ?_, ?_⟩
  · have := S.pt (T.symm y) (z1 y k1) fun e => by have := k2 e; rw [hp'] at this; exact (mul_eq_zero.1 this).resolve_left (b0 e).ne'
    simpa using this
  · have K := S.ind (T.symm y) (by simpa using y0) (z1 y k1) (fun e => by have := k2 e; rw [hp'] at this; exact nonneg_of_mul_nonneg_right this (b0 e)) (α * a) (fun e => c e * b e)
      (fun e k => by rw [hc e (by rw [hp']; exact mul_ne_zero (b0 e).ne' k), zero_mul]) (by
        refine dotProduct_eq_zero _ fun z => ?_
        have := congrArg (fun v : EV m => v ⬝ᵥ T z) e
        simp only [add_dotProduct, sum_dotProduct, smul_dotProduct, zero_dotProduct, hh, hp, smul_eq_mul] at this
        simp only [add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, mul_assoc]; exact this)
    exact ⟨(mul_eq_zero.1 K.1).resolve_right a0.ne', fun e => (mul_eq_zero.1 (K.2 e)).resolve_right (b0 e).ne'⟩
  · obtain ⟨y, k1, k2, k3⟩ := S.fac e
    exact ⟨T y, by rw [hh, k1, mul_zero], by rw [hp, k2, mul_zero], fun e' k => by rw [hp]; exact mul_pos (b0 e') (k3 e' k)⟩
  · obtain ⟨u, k1, k2⟩ := S.up
    exact ⟨T u, by rw [hh]; exact mul_neg_of_pos_of_neg a0 k1, fun e => by rw [hp]; exact mul_pos (b0 e) (k2 e)⟩

/-- SOURCE. st:goodopen, second sentence: a linear bijection of E with rational matrix, and rational positive factors at the single forms, take good stars to good stars.
HAND PROOF. Carry the family back by the inverse bijection and the inverse factors, take the hosts, and carry them forward; matrices and factors are rational and do not depend on y, so regular coordinates stay regular.
FIDELITY. E = R^m with its rational structure. L is the bijection; the image of a form p is the form p' with p'(L y) = (factor) p(y). The factor a of the marked form h is allowed too. -/
theorem good_image {m : ℕ} {I : Type} [Fintype I] {h h' : EV m} {p p' : I → EV m} (G : FGoodStarR h p) (L : EV m ≃ₗ[ℝ] EV m) (Lr : ∀ i j, ∃ x : ℚ, L (Pi.single j 1) i = x)
    {a : ℚ} {b : I → ℚ} (a0 : 0 < a) (b0 : ∀ e, 0 < b e) (hh : ∀ y, h' ⬝ᵥ L y = a * (h ⬝ᵥ y)) (hp : ∀ e y, p' e ⬝ᵥ L y = b e * (p e ⬝ᵥ y)) : FGoodStarR h' p' := by
  have a0' : (0 : ℝ) < a := by exact_mod_cast a0
  have b0' : ∀ e, (0 : ℝ) < b e := fun e => by exact_mod_cast b0 e
  have S' : Star h' p' := star_map G.1 L a0' b0' hh hp
  let M : Matrix (Fin m) (Fin m) ℝ := fun i j => (a : ℝ)⁻¹ * L (Pi.single j 1) i
  have hM : ∀ y, M *ᵥ y = (a : ℝ)⁻¹ • L y := fun y => by
    funext i
    have e : y = ∑ j, y j • (Pi.single j 1 : EV m) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [e, map_sum]
    simp only [map_smul, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Matrix.mulVec, dotProduct, M, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have Md : M.det ≠ 0 := fun k => by
    obtain ⟨y, y0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 k
    rw [hM, smul_eq_zero, or_iff_right (inv_ne_zero a0'.ne')] at hy
    exact y0 (by simpa using hy)
  have vm : ∀ z y : EV m, (z ᵥ* M) ⬝ᵥ y = (a : ℝ)⁻¹ * (z ⬝ᵥ L y) := fun z y => by rw [← Matrix.dotProduct_mulVec, hM, dotProduct_smul, smul_eq_mul]
  have ext : ∀ z z' : EV m, (∀ y, z ⬝ᵥ y = z' ⬝ᵥ y) → z = z' := fun z z' k => by
    funext i; have := k (Pi.single i 1); simpa using this
  refine fgood_tr G S' (M := M) Md (fun i j => ?_) (b := fun e => (a : ℝ) * (b e : ℝ)⁻¹) (fun e => mul_pos a0' (inv_pos.2 (b0' e))) (fun e => ?_) ?_ fun e => ?_
  · obtain ⟨x, hx⟩ := Lr i j
    have : M i j = ((a⁻¹ * x : ℚ) : ℝ) := by show (a : ℝ)⁻¹ * _ = _; rw [hx]; push_cast; ring
    rw [this]; exact rq_rat _
  · have : (a : ℝ) * (b e : ℝ)⁻¹ = ((a * (b e)⁻¹ : ℚ) : ℝ) := by push_cast; ring
    rw [this]; exact rq_rat _
  · refine ext _ _ fun y => ?_
    rw [vm, hh, ← mul_assoc, inv_mul_cancel₀ a0'.ne', one_mul]
  · refine ext _ _ fun y => ?_
    have := (b0' e).ne'
    rw [smul_dotProduct, vm, hp, smul_eq_mul]; field_simp

/-! ## st:corner -/
/-- (A) and (B) of st:corner for the vectors a^r, r in Fin 3 + μ (the first three are a^1, a^2, a^3): positive entries; T = {z ≥ 0, ⟨a^r,z⟩ ≥ 1} is simple, that is, at each of its points
the linear parts of the tight inequalities are linearly independent; for each of the D + R inequalities some point of T has only this one tight, so it gives a facet; and (B). -/
structure CornerOK {D : ℕ} {μ : Type} [Fintype μ] (α : Fin 3 ⊕ μ → Fin D → ℝ) : Prop where
  pos : ∀ r s, 0 < α r s
  simple : ∀ z : Fin D → ℝ, (∀ s, 0 ≤ z s) → (∀ r, 1 ≤ ∑ s, α r s * z s) → ∀ (d : Fin D → ℝ) (g : Fin 3 ⊕ μ → ℝ), (∀ s, z s ≠ 0 → d s = 0) → (∀ r, ∑ s, α r s * z s ≠ 1 → g r = 0) →
    (∀ s, d s + ∑ r, g r * α r s = 0) → (∀ s, d s = 0) ∧ ∀ r, g r = 0
  fz : ∀ s, ∃ z : Fin D → ℝ, z s = 0 ∧ (∀ s', s' ≠ s → 0 < z s') ∧ ∀ r, 1 < ∑ s, α r s * z s
  fa : ∀ r, ∃ z : Fin D → ℝ, (∀ s, 0 < z s) ∧ ∑ s, α r s * z s = 1 ∧ ∀ r', r' ≠ r → 1 < ∑ s, α r' s * z s
  B : ∀ s, α (.inl 0) s - 2 * α (.inl 1) s + α (.inl 2) s ≠ 0

theorem cornerOK_of_tab {D : ℕ} (hD : 2 ≤ D) {μ : Type} [Fintype μ] {η : ℝ} {α : Fin 3 ⊕ μ → Fin D → ℝ} (h : TabR η α) : CornerOK α where
  pos r s := by linarith [h.lo r s]
  simple z z0 hz d g hd hg h2 := by
    have k := h.rel z0 hz hd hg h2
    exact ⟨fun s => by have := h2 s; simpa [k] using this, k⟩
  fz s := by
    classical
    refine ⟨fun s' => if s' = s then 0 else 2, by simp, fun s' k => by simp [k], fun r => ?_⟩
    obtain ⟨s1, hs1⟩ : ∃ s1 : Fin D, s1 ≠ s := by
      have : Nontrivial (Fin D) := Fin.nontrivial_iff_two_le.2 hD
      exact exists_ne s
    have := Finset.single_le_sum (f := fun s' => α r s' * (if s' = s then (0 : ℝ) else 2)) (fun i _ => mul_nonneg (by linarith [h.lo r i]) (by split_ifs <;> norm_num)) (Finset.mem_univ s1)
    simp only [ite_eq_right hs1] at this
    linarith [h.lo r s1]
  fa := h.fac
  B := h.dt

/-- SOURCE. st:corner: there are rational vectors a^1..a^R in R^D with positive entries with (A) and (B), and all lists of vectors near them have the same properties.
HAND PROOF. (Library, `tab_open`.) Start with a^r = (10 - x_r, 1 + x_r^2, 1, .., 1) with different numbers x_r in (0,1]; at z = (2 x_r, 1, .., 1) the vector a^r alone gives the least value, so each inequality gives a facet, also after a small change.
The conditions for a simple T and for (B) are that finitely many determinants, not identically 0, do not vanish; they hold on an open dense set. So the lists with all properties contain a non-empty open set, and this contains a rational list. No induction on R is needed.
FIDELITY. R = 3 + |μ| is any number ≥ 3 (the paper has R = n + 4, that is |μ| = n + 1); D ≥ 2 (the paper has D ≥ 3). "Simple" and "facet" are written out in `CornerOK`. The proof is not the induction of the paper. -/
theorem corner_many (D : ℕ) (hD : 2 ≤ D) (μ : Type) [Fintype μ] : ∃ a : Fin 3 ⊕ μ → Fin D → ℚ, ∃ δ : ℝ, 0 < δ ∧
    ∀ α : Fin 3 ⊕ μ → Fin D → ℝ, (∀ r s, |α r s - a r s| < δ) → CornerOK α := by
  obtain ⟨η, W, oW, neW, hW⟩ := tab_open μ hD
  obtain ⟨α0, h0, r0⟩ := PT4.Fa.rat_denseQ.inter_open_nonempty W oW neW
  have r1 : ∀ r s, ∃ x : ℚ, (x : ℝ) = α0 r s := fun r s => r0 r s
  choose a ha using r1
  obtain ⟨δ, d0, hδ⟩ := PT4.Pa.box (oW.mem_nhds h0)
  exact ⟨a, δ, d0, fun α h => cornerOK_of_tab hD (hW _ (hδ α fun r s => by rw [← ha]; exact h r s))⟩

/-! ## st:frame -/
/-- the forms at an edge l = {v, w}: H_1..H_D are independent and 0 on l, S is the form 1, θ is 0 at v and 1 at w -/
structure EdgeForms {D : ℕ} (H : Fin D → EV (D + 2)) (S θ v w : EV (D + 2)) : Prop where
  ind : ∀ d : Fin D → ℝ, ∑ s, d s • H s = 0 → d = 0
  hv : ∀ s, H s ⬝ᵥ v = 0
  hw : ∀ s, H s ⬝ᵥ w = 0
  Sv : S ⬝ᵥ v = 1
  Sw : S ⬝ᵥ w = 1
  tv : θ ⬝ᵥ v = 0
  tw : θ ⬝ᵥ w = 1

/-- the numbers η_1 = 0, η_2 = 1, η_3 = 2, η_(3+m) = 3 + (u_m + 1)/2 of (4.4) -/
noncomputable def eta {μ : Type} (u : μ → ℝ) : Fin 3 ⊕ μ → ℝ := qr fun m => 3 + (u m + 1) / 2

/-- the cuts E^r = Σ_s a^r_s H_s - ε (1 + κ η_r θ) of (4.5) -/
noncomputable def cut {D m : ℕ} {μ : Type} (a : Fin 3 ⊕ μ → Fin D → ℝ) (ε κ : ℝ) (u : μ → ℝ) (H : Fin D → EV m) (S θ : EV m) (r : Fin 3 ⊕ μ) : EV m :=
  ∑ s, a r s • H s - ε • (S + (κ * eta u r) • θ)

/-- [p, p'] = det(H_1, .., H_D, p, p') -/
noncomputable def brk {D : ℕ} (H : Fin D → EV (D + 2)) (p p' : EV (D + 2)) : ℝ := br (bk H p p')

section

variable {D : ℕ} {H : Fin D → EV (D + 2)} {S θ v w : EV (D + 2)}

/-- H_1..H_D, 1, θ are independent -/
theorem EdgeForms.li (F : EdgeForms H S θ v w) {d : Fin D → ℝ} {x y : ℝ} (h : ∑ s, d s • H s + x • S + y • θ = 0) : d = 0 ∧ x = 0 ∧ y = 0 := by
  have a1 := congrArg (· ⬝ᵥ v) h
  have a2 := congrArg (· ⬝ᵥ w) h
  simp only [add_dotProduct, sum_dotProduct, smul_dotProduct, F.hv, F.hw, F.Sv, F.Sw, F.tv, F.tw, zero_dotProduct, smul_eq_mul, mul_zero, Finset.sum_const_zero, mul_one, zero_add, add_zero] at a1 a2
  have y0 : y = 0 := by linarith
  subst a1; subst y0
  exact ⟨F.ind d (by simpa using h), rfl, rfl⟩

theorem EdgeForms.br_ne (F : EdgeForms H S θ v w) : brk H S θ ≠ 0 := by
  intro k
  obtain ⟨z, z0, hz⟩ := Matrix.exists_vecMul_eq_zero_iff.2 k
  apply z0
  have e : ∑ s : Fin D, z s.castSucc.castSucc • H s + z (Fin.last D).castSucc • S + z (Fin.last (D + 1)) • θ = 0 := by
    funext j
    have := congrFun hz j
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc, bk, Fin.snoc_castSucc, Fin.snoc_last] at this
    simpa [Finset.sum_apply] using this
  obtain ⟨a1, a2, a3⟩ := F.li e
  funext i
  refine Fin.lastCases a3 (fun i => ?_) i
  refine Fin.lastCases a2 (fun i => congrFun a1 i) i

/-- each form is a combination of H_1..H_D, 1, θ -/
theorem EdgeForms.span (F : EdgeForms H S θ v w) (z : EV (D + 2)) : ∃ (d : Fin D → ℝ) (x y : ℝ), z = ∑ s, d s • H s + x • S + y • θ := by
  let g : Option (Option (Fin D)) → EV (D + 2) := fun o => o.elim θ fun o => o.elim S H
  have li : LinearIndependent ℝ g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [Fintype.sum_option, g, Option.elim] at hc
    obtain ⟨a1, a2, a3⟩ := F.li (d := fun s => c (some (some s))) (x := c (some none)) (y := c none) (by rw [← hc]; abel)
    rintro (_ | _ | s)
    exacts [a3, a2, congrFun a1 s]
  have sp := li.span_eq_top_of_card_eq_finrank' (by simp)
  have hz : z ∈ Submodule.span ℝ (Set.range g) := by rw [sp]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hz
  refine ⟨fun s => c (some (some s)), c (some none), c none, ?_⟩
  rw [← hc]; simp only [Fintype.sum_option, g, Option.elim]; abel

variable {μ : Type} {a : Fin 3 ⊕ μ → Fin D → ℝ} {ε κ : ℝ} {u : μ → ℝ}

/-- SOURCE. st:frame, first sentence: [E^r, E^r'] = λ (η_r' - η_r) with a number λ ≠ 0 that does not depend on r, r'.
HAND PROOF. Modulo the span of the H_s the form E^r is -ε(1 + κ η_r θ). So [E^r, E^r'] = ε² κ (η_r' - η_r) det(H_1, .., H_D, 1, θ), and the last determinant is not 0, because 1 and θ are independent on the line through v and w.
FIDELITY. The edge is given by what the paper uses of it (`EdgeForms`): the D independent forms H_s that are 0 at v and w, the form 1 and the form θ with θ(v) = 0, θ(w) = 1. The vectors a^r are arbitrary here. -/
theorem frame_bracket (F : EdgeForms H S θ v w) (e0 : 0 < ε) (k0 : 0 < κ) : ∃ lam : ℝ, lam ≠ 0 ∧ ∀ r r', brk H (cut a ε κ u H S θ r) (cut a ε κ u H S θ r') = lam * (eta u r' - eta u r) := by
  refine ⟨ε * ε * κ * brk H S θ, mul_ne_zero (by positivity) F.br_ne, fun r r' => ?_⟩
  have := ecr_br a ε κ (fun m => 3 + (u m + 1) / 2) H S θ r r'
  show br (bk H (EcR a ε κ _ H S θ r) (EcR a ε κ _ H S θ r')) = _
  rw [this]; unfold brk eta; ring

/-- SOURCE. st:frame, second sentence and (4.8): for r > 3, χ_r = [E^1,E^r][E^2,E^3] / ([E^2,E^r][E^1,E^3]) = η_r / (2(η_r - 1)) and η_r = 2 χ_r / (2 χ_r - 1).
HAND PROOF. Put the brackets λ(η_r' - η_r) with η_1 = 0, η_2 = 1, η_3 = 2 into the quotient; η_r ≥ 3, so no denominator is 0.
FIDELITY. The index r = 3 + m is the name m of μ; the bound -1 ≤ u_m of (2.3) is the hypothesis. It is also said that the denominators are not 0. -/
theorem frame_cross (F : EdgeForms H S θ v w) (e0 : 0 < ε) (k0 : 0 < κ) (m : μ) (hu : -1 ≤ u m) :
    let E := cut a ε κ u H S θ
    let χ := brk H (E (.inl 0)) (E (.inr m)) * brk H (E (.inl 1)) (E (.inl 2)) / (brk H (E (.inl 1)) (E (.inr m)) * brk H (E (.inl 0)) (E (.inl 2)))
    let η := eta u (.inr m)
    brk H (E (.inl 1)) (E (.inr m)) * brk H (E (.inl 0)) (E (.inl 2)) ≠ 0 ∧ 2 * (η - 1) ≠ 0 ∧ χ = η / (2 * (η - 1)) ∧ 2 * χ - 1 ≠ 0 ∧ η = 2 * χ / (2 * χ - 1) := by
  intro E χ η
  obtain ⟨l, l0, hl⟩ := frame_bracket (a := a) (u := u) F e0 k0
  have h3 : 3 ≤ η := by show 3 ≤ 3 + (u m + 1) / 2; linarith
  have e0 : eta u (.inl 0) = 0 := rfl
  have e1 : eta u (.inl 1) = 1 := rfl
  have e2 : eta u (.inl 2) = 2 := rfl
  have n1 : η - 1 ≠ 0 := by intro k; linarith
  have dn : brk H (E (.inl 1)) (E (.inr m)) * brk H (E (.inl 0)) (E (.inl 2)) ≠ 0 := by
    simp only [E, hl, e0, e1, e2]; exact mul_ne_zero (mul_ne_zero l0 n1) (mul_ne_zero l0 (by norm_num))
  have c : χ = η / (2 * (η - 1)) := by
    simp only [χ, E, hl, e0, e1, e2]
    show l * (η - 0) * (l * (2 - 1)) / (l * (η - 1) * (l * (2 - 0))) = _
    field_simp; ring
  have d : 2 * χ - 1 = 1 / (η - 1) := by rw [c]; field_simp; ring
  refine ⟨dn, mul_ne_zero two_ne_zero n1, c, by rw [d]; exact one_div_ne_zero n1, ?_⟩
  rw [d, c]; field_simp

/-- SOURCE. st:frame, last sentence: if a linear bijection of E* has all of H_1..H_D, E^1..E^R as eigenvectors, it is a multiple of the identity.
HAND PROOF. Let A E^r = μ_r E^r and A H_s = c_s H_s. By η = 0, 1, 2 we have E^1 - 2E^2 + E^3 = Σ_s d_s H_s with d_s = a^1_s - 2a^2_s + a^3_s ≠ 0 by (B). Apply A and compare the values at v and at w: μ_1 = μ_2 = μ_3 =: μ. Compare the coefficients at H_s: c_s = μ.
So A is μ at H_1..H_D, E^1, E^2, hence at 1 and θ, and these forms span E*. (The paper argues with A - μ on the plane E*/Q; the determinant is the same.)
FIDELITY. The hypothesis is needed for E^1, E^2, E^3 only. (B) is the hypothesis hB. -/
theorem frame_eigen (F : EdgeForms H S θ v w) (e0 : 0 < ε) (k0 : 0 < κ) (hB : ∀ s, a (.inl 0) s - 2 * a (.inl 1) s + a (.inl 2) s ≠ 0) (A : EV (D + 2) ≃ₗ[ℝ] EV (D + 2))
    (h1 : ∀ s, ∃ c : ℝ, A (H s) = c • H s) (h2 : ∀ r, ∃ c : ℝ, A (cut a ε κ u H S θ r) = c • cut a ε κ u H S θ r) : ∃ c : ℝ, ∀ z, A z = c • z := by
  choose c hc using h1
  choose m hm using h2
  have q0 : eta u (.inl 0) = 0 := rfl
  have q1 : eta u (.inl 1) = 1 := rfl
  have q2 : eta u (.inl 2) = 2 := rfl
  have ex : ∀ r, cut a ε κ u H S θ r = ∑ s, a r s • H s + (-ε) • S + (-(ε * κ * eta u r)) • θ := fun r => by
    unfold cut; rw [smul_add, smul_smul]; module
  have Aex : ∀ r, ∑ s, (a r s * (m r - c s)) • H s + (m r * -ε) • S + (m r * -(ε * κ * eta u r)) • θ = (-ε) • A S + (-(ε * κ * eta u r)) • A θ := fun r => by
    have k := hm r
    rw [ex, map_add, map_add, map_sum, smul_add, smul_add, Finset.smul_sum] at k
    simp only [map_smul, hc, smul_smul] at k
    have : ∑ s, (a r s * (m r - c s)) • H s = ∑ s, (m r * a r s) • H s - ∑ s, (a r s * c s) • H s := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ => by rw [← sub_smul]; congr 1; ring
    rw [this, sub_add_eq_add_sub, sub_add_eq_add_sub, ← k]; abel
  have r0 := Aex (.inl 0); have r1 := Aex (.inl 1); have r2 := Aex (.inl 2)
  rw [q0] at r0; rw [q1] at r1; rw [q2] at r2
  have key : ∑ s, (a (.inl 0) s * (m (.inl 0) - c s) - 2 * (a (.inl 1) s * (m (.inl 1) - c s)) + a (.inl 2) s * (m (.inl 2) - c s)) • H s +
      ((m (.inl 0) - 2 * m (.inl 1) + m (.inl 2)) * -ε) • S + ((-2 * m (.inl 1) + 2 * m (.inl 2)) * -(ε * κ)) • θ = 0 := by
    have : ∑ s, (a (.inl 0) s * (m (.inl 0) - c s) - 2 * (a (.inl 1) s * (m (.inl 1) - c s)) + a (.inl 2) s * (m (.inl 2) - c s)) • H s =
        ∑ s, (a (.inl 0) s * (m (.inl 0) - c s)) • H s - (2 : ℝ) • ∑ s, (a (.inl 1) s * (m (.inl 1) - c s)) • H s + ∑ s, (a (.inl 2) s * (m (.inl 2) - c s)) • H s := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => by module
    rw [this]
    linear_combination (norm := module) r0 - (2 : ℝ) • r1 + r2
  obtain ⟨b1, b2, b3⟩ := F.li key
  have ek : ε * κ ≠ 0 := by positivity
  have m12 : m (.inl 1) = m (.inl 2) := by
    have := (mul_eq_zero.1 b3).resolve_right (neg_ne_zero.2 ek); linarith
  have m01 : m (.inl 0) = m (.inl 1) := by
    have := (mul_eq_zero.1 b2).resolve_right (neg_ne_zero.2 e0.ne'); linarith
  have cs : ∀ s, c s = m (.inl 1) := fun s => by
    have := congrFun b1 s
    simp only [Pi.zero_apply] at this
    rw [m01, ← m12] at this
    have : (a (.inl 0) s - 2 * a (.inl 1) s + a (.inl 2) s) * (m (.inl 1) - c s) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left (hB s)]
  have AS : A S = m (.inl 1) • S := by
    simp only [m01, cs, sub_self, mul_zero, zero_smul, Finset.sum_const_zero, zero_add, neg_zero, add_zero] at r0
    rw [mul_comm, mul_smul] at r0
    exact (smul_right_injective _ (neg_ne_zero.2 e0.ne') r0).symm
  have At : A θ = m (.inl 1) • θ := by
    simp only [cs, sub_self, mul_zero, zero_smul, Finset.sum_const_zero, zero_add, AS, smul_smul] at r1
    rw [mul_comm (-ε), add_right_inj, mul_comm, mul_smul] at r1
    exact (smul_right_injective _ (neg_ne_zero.2 (by rw [mul_one]; exact ek)) r1).symm
  refine ⟨m (.inl 1), fun z => ?_⟩
  obtain ⟨d, x, y, rfl⟩ := F.span z
  rw [map_add, map_add, map_sum, map_smul, map_smul, AS, At, smul_add, smul_add, Finset.smul_sum]
  simp only [map_smul, hc, cs]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun s _ => smul_comm _ _ _
    · exact smul_comm _ _ _
  · exact smul_comm _ _ _

end

end PLM3
