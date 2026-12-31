/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.Core
public import Library.SymmetryExactAnyDim.Edges

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The group on the core, the slopes, and the frame lemma at an edge for the core.
WORDS. The corners are named G x Q: Q = the orbits of the corners, (a,q) = the image of the corner q under a (G acts freely on the flags). `sh g (a,q)` = (g a, q). Y = the states, with an action of G; ze : Y -> R^nu injective, |ze| <= 1. `zz y v` = ze(a^(-1) y) for v = (a,q): the state seen from the corner v. At an edge v, w: odd part o = (sign of the pair of orbits; (zz y v - zz y w)/2), even part e = (zz y v + zz y w)/2. The slopes: 0; o_m/2, o_m, o_m^3; o_m e_j. Here one list serves both: at a free edge the two ends are in different orbits, and the sign of the pair (1 or -1) is an odd part that is not 0. So Lemma 4 (F) and (M) are one lemma.
(`fl_sh`) g fl(v,i) and fl(g v,i) are the corner that differs from g v at the place i. (`cut_sh`) the slopes satisfy sl(g y, g v) = sl(y, v), so g maps the cut of (y,v) to the cut of (g y, g v). (`frameS`) Some odd part is not 0: at a mirror edge w = g v, zz y v = zz y w would say g y = y. By `edge_mirror` the frame change is a scalar and o, e are the same, so y' = y; or it is a scalar times the reflection of the edge and o changes its sign: then the sign of the pair of orbits is 0, so w = g v, y' = g y, and the frame change is a scalar times R g.

Notes on the statements. `nf` is the hypothesis that no reflection fixes a state, in the form: if g takes an end of an edge to the other end, then g y /= y for all y. No cited theorem.

=== STATEMENTS
* sh, zz : The group on the core, the slopes, and the frame lemma at an edge for the core. WORDS: The corners are named G x Q: Q = the orbits of the corners, (a,q) = the image of the corner q under a (G acts freely on the flags). `sh g (a,q)` = (g a, q). Y = the states, with an action of G; ze : Y -> R^nu injective, |ze| <= 1. `zz y v` = ze(a^(-1) y) for v = (a,q): the state seen from the corner v. At an edge v, w: odd part o = (sign of the pair of orbits; (zz y v - zz y w)/2), even part e = (zz y v + zz y w)/2. The slopes: 0; o_m/2, o_m, o_m^3; o_m e_j. Here one list serves both: at a free edge the two ends are in different orbits, and the sign of the pair (1 or -1) is an odd part that is not 0. So Lemma 4 (F) and (M) are one lemma.
* li_of_ker : Vectors that see everything are independent
* edge_ker : The forms of an edge with s and tau see everything
* edge_basis : The basis of the forms at an edge
* frameS : THE FRAME LEMMA: one state and one frame, or the reflection of the edge
-/

/-! # Symmetry exact any dim: frame

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Syd

open PT4.Dm PT4.Dm.Ct

section

variable {D : ℕ} {N G Q : Type} [Group G] [MulAction G N]

/-- the group on the corners -/
def sh (g : G) (v : G × Q) : G × Q := (g * v.1, v.2)

variable (X : SCmb D N (G × Q)) (cc : ∀ g v i, X.c (sh g v) i = g • X.c v i)

include cc

theorem fl_sh (g : G) (v i) : X.fl (sh g v) i = sh g (X.fl v i) := by
  rcases X.f3 (sh g v) (sh g (X.fl v i)) i fun j h => by rw [cc, cc, X.f1 v i j h] with h | h
  · exfalso
    have h1 : g * (X.fl v i).1 = g * v.1 := (Prod.ext_iff.1 h).1
    have h2 : (X.fl v i).2 = v.2 := (Prod.ext_iff.1 h).2
    exact X.fne v i (Prod.ext (mul_left_cancel h1) h2)
  · exact h.symm

theorem fl_inv {g : G} {v : G × Q} {i} (h : sh g v = X.fl v i) : sh g (X.fl v i) = v ∧ sh g⁻¹ v = X.fl v i := by
  have h1 : sh g (X.fl v i) = v := by rw [← fl_sh X cc, h, X.ff]
  refine ⟨h1, ?_⟩
  conv_lhs => rw [← h1]
  exact Prod.ext (inv_mul_cancel_left _ _) rfl

end

section

variable {D : ℕ} {N G Q : Type} [Group G] [MulAction G N] [Fintype G] [Fintype Q] {X : SCmb D N (G × Q)} (cc : ∀ g v i, X.c (sh g v) i = g • X.c v i)
  {H : N → EV (D + 2)} {s : EV (D + 2)} {u : G × Q → EV (D + 2)} (R : SRl X H s u) {T : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2)} (hH : ∀ g n y, H (g • n) ⬝ᵥ T g y = H n ⬝ᵥ y) (hs : ∀ g y, s ⬝ᵥ T g y = s ⬝ᵥ y)

include cc R hH hs

theorem u_sh (g : G) (v) : T g (u v) = u (sh g v) := by
  obtain ⟨t, ht⟩ := R.uk (sh g v) (T g (u v)) fun i => by rw [cc, hH]; exact (R.un _ v).2.2 ⟨i, rfl⟩
  have := hs g (u v)
  rw [ht, dotProduct_smul, R.us, R.us, smul_eq_mul, mul_one] at this
  rw [ht, this, one_smul]

theorem tau_sh (g : G) (v i y) : tau X H u (sh g v) i ⬝ᵥ T g y = tau X H u v i ⬝ᵥ y := by
  simp only [tau, sub_dotProduct, smul_dotProduct, fl_sh X cc, cc, hH, ← u_sh cc R hH hs]

theorem cut_sh {ρ : Type} {τ : Fin (D + 1) → ρ → Fin D → ℝ} {ep ka : ℝ} {sl sl' : G × Q → Fin (D + 1) → ρ → ℝ} (g : G) (v i r y) (h : sl' (sh g v) i r = sl v i r) :
    cut X H s u τ ep ka sl' (sh g v) i r ⬝ᵥ T g y = cut X H s u τ ep ka sl v i r ⬝ᵥ y := by
  simp only [cut_dot, cc, hH, hs, tau_sh cc R hH hs, h]

theorem cap_sh {ep : ℝ} (g : G) (v y) : cap X H s ep (sh g v) ⬝ᵥ T g y = cap X H s ep v ⬝ᵥ y := by
  simp only [cap_dot, cc, hH, hs]

end

section

variable {G Q Y ν : Type} [Group G] [Fintype Q] [MulAction G Y] (ze : Y → ν → ℝ)

def zz (y : Y) (v : G × Q) : ν → ℝ := ze (v.1⁻¹ • y)

noncomputable def sg (q q' : Q) : ℝ := if Fintype.equivFin Q q < Fintype.equivFin Q q' then 1 else if Fintype.equivFin Q q' < Fintype.equivFin Q q then -1 else 0

theorem sg_neg (q q' : Q) : sg q' q = -sg q q' := by
  unfold sg
  rcases lt_trichotomy (Fintype.equivFin Q q) (Fintype.equivFin Q q') with h | h | h
  · simp [h, h.not_gt]
  · simp [h]
  · simp [h, h.not_gt]

theorem sg_zero {q q' : Q} (h : sg q q' = 0) : q = q' := by
  unfold sg at h
  split_ifs at h with h1 h2
  · norm_num at h
  · norm_num at h
  · exact (Fintype.equivFin Q).injective (le_antisymm (not_lt.1 h2) (not_lt.1 h1))

theorem sg_abs (q q' : Q) : |sg q q'| ≤ 1 := by unfold sg; split_ifs <;> simp

noncomputable def oo (y : Y) (v w : G × Q) : Option ν → ℝ
  | none => sg v.2 w.2
  | some j => (zz ze y v j - zz ze y w j) / 2

noncomputable def ev' (y : Y) (v w : G × Q) : Option ν → ℝ
  | none => 0
  | some j => (zz ze y v j + zz ze y w j) / 2

/-- the names of the rows -/
abbrev Mu (ν : Type) : Type := (Option ν × Fin 3) ⊕ (Option ν × Option ν)

noncomputable def slo (y : Y) (v w : G × Q) : Fin 3 ⊕ Mu ν → ℝ
  | .inl _ => 0
  | .inr (.inl (m, 0)) => oo ze y v w m / 2
  | .inr (.inl (m, 1)) => oo ze y v w m
  | .inr (.inl (m, 2)) => oo ze y v w m ^ 3
  | .inr (.inr (m, j)) => oo ze y v w m * ev' ze y v w j

theorem oo_neg (y : Y) (v w : G × Q) : oo ze y w v = -oo ze y v w := by
  funext m; rcases m with _ | j
  · exact sg_neg _ _
  · show (_ - _) / 2 = -((_ - _) / 2); ring

theorem ev_sym (y : Y) (v w : G × Q) : ev' ze y w v = ev' ze y v w := by
  funext m; rcases m with _ | j
  · rfl
  · show (_ + _) / 2 = (_ + _) / 2; ring

theorem slo_neg (y : Y) (v w : G × Q) (r) : slo ze y w v r = -slo ze y v w r := by
  have h := fun m => congrFun (oo_neg ze y v w) m
  rcases r with _ | ⟨m, k⟩ | ⟨m, j⟩
  · exact neg_zero.symm
  · fin_cases k
    · show oo ze y w v m / 2 = -(oo ze y v w m / 2); rw [h, Pi.neg_apply]; ring
    · exact h m
    · show oo ze y w v m ^ 3 = -(oo ze y v w m ^ 3); rw [h, Pi.neg_apply]; ring
  · show oo ze y w v m * _ = -(oo ze y v w m * _); rw [h, ev_sym, Pi.neg_apply]; ring

variable (zb : ∀ y j, |ze y j| ≤ 1)

include zb

theorem oo_abs (y : Y) (v w : G × Q) (m) : |oo ze y v w m| ≤ 1 := by
  rcases m with _ | j
  · exact sg_abs _ _
  · have a := abs_le.1 (zb (v.1⁻¹ • y) j); have b := abs_le.1 (zb (w.1⁻¹ • y) j)
    show |(ze (v.1⁻¹ • y) j - ze (w.1⁻¹ • y) j) / 2| ≤ 1
    exact abs_le.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩

theorem ev_abs (y : Y) (v w : G × Q) (m) : |ev' ze y v w m| ≤ 1 := by
  rcases m with _ | j
  · show |(0 : ℝ)| ≤ 1; simp
  have a := abs_le.1 (zb (v.1⁻¹ • y) j); have b := abs_le.1 (zb (w.1⁻¹ • y) j)
  show |(ze (v.1⁻¹ • y) j + ze (w.1⁻¹ • y) j) / 2| ≤ 1
  exact abs_le.2 ⟨by linarith [a.1, b.1], by linarith [a.2, b.2]⟩

theorem slo_abs (y : Y) (v w : G × Q) (r) : |slo ze y v w r| ≤ 1 := by
  have h := oo_abs ze zb y v w
  rcases r with _ | ⟨m, k⟩ | ⟨m, j⟩
  · show |(0 : ℝ)| ≤ 1; simp
  · fin_cases k
    · show |oo ze y v w m / 2| ≤ 1; rw [abs_div, abs_two]; linarith [h m]
    · exact h m
    · show |oo ze y v w m ^ 3| ≤ 1; rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (h m)
  · show |oo ze y v w m * ev' ze y v w j| ≤ 1; rw [abs_mul]; exact mul_le_one₀ (h m) (abs_nonneg _) (ev_abs ze zb y v w j)

omit zb in
theorem zz_sh (g : G) (y : Y) (v : G × Q) : zz ze (g • y) (sh g v) = zz ze y v := by
  show ze ((g * v.1)⁻¹ • g • y) = ze (v.1⁻¹ • y)
  rw [smul_smul, _root_.mul_inv_rev, inv_mul_cancel_right]

omit zb in
theorem slo_sh (g : G) (y : Y) (v w : G × Q) (r) : slo ze (g • y) (sh g v) (sh g w) r = slo ze y v w r := by
  have h1 : oo ze (g • y) (sh g v) (sh g w) = oo ze y v w := by
    funext m; rcases m with _ | j
    · rfl
    · show (zz ze _ _ j - zz ze _ _ j) / 2 = _; rw [zz_sh, zz_sh]; rfl
  have h2 : ev' ze (g • y) (sh g v) (sh g w) = ev' ze y v w := by
    funext m; rcases m with _ | j
    · rfl
    · show (zz ze _ _ j + zz ze _ _ j) / 2 = _; rw [zz_sh, zz_sh]; rfl
  rcases r with _ | ⟨m, k⟩ | ⟨m, j⟩
  · rfl
  · fin_cases k
    · show oo ze _ _ _ m / 2 = _; rw [h1]; rfl
    · show oo ze _ _ _ m = _; rw [h1]; rfl
    · show oo ze _ _ _ m ^ 3 = _; rw [h1]; rfl
  · show oo ze _ _ _ m * ev' ze _ _ _ j = _; rw [h1, h2]; rfl

end

/-- vectors that see everything are independent -/
theorem li_of_ker {ι : Type} [Fintype ι] {m : ℕ} (w : ι → EV m) (hc : Fintype.card ι = m) (h : ∀ y, (∀ i, w i ⬝ᵥ y = 0) → y = 0) : LinearIndependent ℝ w := by
  let φ : EV m →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun i => dotProductBilin ℝ ℝ (w i)
  have hφ : ∀ y i, φ y i = w i ⬝ᵥ y := fun y i => rfl
  have inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun y hy => h y fun i => by rw [← hφ, hy]; rfl
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [finrank_fin_fun, finrank_fintype_fun_eq_card, hc])).1 inj
  rw [Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨y, hy⟩ := sur c
  have h1 := congrArg (· ⬝ᵥ y) hc
  simp only [sum_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul, ← hφ, hy] at h1
  intro i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (c i)).1 h1 i (Finset.mem_univ i)
  exact mul_self_eq_zero.1 this

section

variable {D : ℕ} {N C : Type} [Fintype C] {X : SCmb D N C} {H : N → EV (D + 2)} {s : EV (D + 2)} {u : C → EV (D + 2)} (R : SRl X H s u)

include R

/-- the forms of an edge with s and tau see everything -/
theorem edge_ker (v i) {y : EV (D + 2)} (h1 : ∀ k, H (X.c v (Fin.succAbove i k)) ⬝ᵥ y = 0) (h2 : s ⬝ᵥ y = 0) (h3 : tau X H u v i ⬝ᵥ y = 0) : y = 0 := by
  have p := R.en v i
  let a := H (X.c v i) ⬝ᵥ y / H (X.c v i) ⬝ᵥ u (X.fl v i)
  obtain ⟨t, ht⟩ := R.uk v (y - a • u (X.fl v i)) fun m => by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rcases qs_cases i m with rfl | ⟨k, rfl⟩
    · show _ - _ / _ * _ = (0 : ℝ); rw [div_mul_cancel₀ _ p.ne', sub_self]
    · rw [h1, (R.un _ (X.fl v i)).2.2 ⟨i.succAbove k, X.f1 v i _ (Fin.succAbove_ne _ _)⟩, mul_zero, sub_zero]
  have e : y = t • u v + a • u (X.fl v i) := by rw [← ht, sub_add_cancel]
  rw [e, dotProduct_add, dotProduct_smul, dotProduct_smul, R.us, R.us] at h2
  rw [e, dotProduct_add, dotProduct_smul, dotProduct_smul, R.t0, R.t1] at h3
  simp only [smul_eq_mul, mul_one, mul_neg] at h2 h3
  rw [e, show t = 0 by linarith, show a = 0 by linarith]; simp

/-- the basis of the forms at an edge -/
theorem edge_basis (v i) : ∃ b : Basis (Fin D ⊕ Bool) ℝ (EV (D + 2)), (∀ k, b (.inl k) = H (X.c v (Fin.succAbove i k))) ∧ b (.inr false) = s ∧ b (.inr true) = tau X H u v i := by
  let w : Fin D ⊕ Bool → EV (D + 2) := Sum.elim (fun k => H (X.c v (i.succAbove k))) fun b => if b then tau X H u v i else s
  have li : LinearIndependent ℝ w := li_of_ker w (by simp) fun y hy => edge_ker R v i (fun k => hy (.inl k)) (hy (.inr false)) (hy (.inr true))
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' w li (by simp), fun k => ?_, ?_, ?_⟩ <;> rw [coe_basisOfLinearIndependentOfCardEqFinrank'] <;> rfl

end

section

variable {D : ℕ} {N G Q Y ν : Type} [Group G] [MulAction G N] [Fintype G] [Fintype Q] [MulAction G Y] {X : SCmb D N (G × Q)} (cc : ∀ g v i, X.c (sh g v) i = g • X.c v i)
  {H : N → EV (D + 2)} {s : EV (D + 2)} {u : G × Q → EV (D + 2)} (R : SRl X H s u) {T : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2)} (hH : ∀ g n y, H (g • n) ⬝ᵥ T g y = H n ⬝ᵥ y) (hs : ∀ g y, s ⬝ᵥ T g y = s ⬝ᵥ y)
  {ze : Y → ν → ℝ} (zi : Function.Injective ze) (nf : ∀ g v i, sh g v = X.fl v i → ∀ y : Y, g • y ≠ y)
  {τ : Fin (D + 1) → (Fin 3 ⊕ Mu ν) → Fin D → ℝ} {ep ka : ℝ}

/-- the slopes of the core -/
noncomputable def slp (X : SCmb D N (G × Q)) (ze : Y → ν → ℝ) (y : Y) (v : G × Q) (i : Fin (D + 1)) (r : Fin 3 ⊕ Mu ν) : ℝ := slo ze y v (X.fl v i) r

theorem slp_odd (y : Y) : Odd X (slp X ze y) := fun v i r => by unfold slp; rw [X.ff, slo_neg]

include cc in
theorem slp_sh (g : G) (y : Y) (v i r) : slp X ze (g • y) (sh g v) i r = slp X ze y v i r := by unfold slp; rw [fl_sh X cc, slo_sh]

/-- the triples of rows with the slopes 0, o_m/2, o_m -/
def trS (m : Option ν) : (Fin 3 ⊕ Mu ν) × (Fin 3 ⊕ Mu ν) := (.inr (.inl (m, 0)), .inr (.inl (m, 1)))

include cc R hH hs zi nf in
/-- THE FRAME LEMMA: one state and one frame, or the reflection of the edge -/
theorem frameS (hD : 0 < D) (e0 : ep ≠ 0) (k0 : ka ≠ 0) (tr : ∀ a, Trip trS (τ a)) (v i) (y y' : Y) (Θ : EV (D + 2) ≃ₗ[ℝ] EV (D + 2))
    (m1 : ∀ k, ∃ c : ℝ, 0 < c ∧ ∀ z, H (X.c v (Fin.succAbove i k)) ⬝ᵥ Θ z = c * (H (X.c v (Fin.succAbove i k)) ⬝ᵥ z))
    (m2 : ∀ r, ∃ c : ℝ, 0 < c ∧ ∀ z, cut X H s u τ ep ka (slp X ze y') v i r ⬝ᵥ Θ z = c * (cut X H s u τ ep ka (slp X ze y) v i r ⬝ᵥ z)) :
    (y = y' ∧ ∃ c : ℝ, 0 < c ∧ ∀ z, Θ z = c • z) ∨ ∃ g, sh g v = X.fl v i ∧ y' = g • y ∧ ∃ c : ℝ, 0 < c ∧ ∀ z, Θ z = c • T g z := by
  classical
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  obtain ⟨b, b1, b2, b3⟩ := edge_basis R v i
  let A : EV (D + 2) →ₗ[ℝ] EV (D + 2) := (LinearMap.toMatrix' Θ.toLinearMap).vecMulLinear
  have hA : ∀ t z, A t ⬝ᵥ z = t ⬝ᵥ Θ z := fun t z => by
    show (t ᵥ* LinearMap.toMatrix' Θ.toLinearMap) ⬝ᵥ z = _
    rw [← Matrix.dotProduct_mulVec, LinearMap.toMatrix'_mulVec]; rfl
  have ext0 : ∀ {t t' : EV (D + 2)}, (∀ z, t ⬝ᵥ z = t' ⬝ᵥ z) → t = t' := fun {t t'} h => by
    ext a; have := h (Pi.single a 1); simpa [dotProduct_single] using this
  have iA : Function.Injective A := fun t t' h => ext0 fun z => by
    have := congrArg (· ⬝ᵥ Θ.symm z) h
    simpa only [hA, LinearEquiv.apply_symm_apply] using this
  have Ee : ∀ y r, cut X H s u τ ep ka (slp X ze y) v i r = Ecut b (τ i) ep ka (slp X ze y v i) r := fun y r => by
    unfold cut Ecut; simp only [b1, b2, b3]
  set w := X.fl v i with hw
  have ne : ∃ m, oo ze y' v w m ≠ 0 := by
    by_contra hc
    push Not at hc
    have q : v.2 = w.2 := sg_zero (hc none)
    have h1 : sh (w.1 * v.1⁻¹) v = w := Prod.ext (inv_mul_cancel_right _ _) q
    refine nf _ v i (fl_inv X cc h1).2 y' ?_
    have h2 : ze (v.1⁻¹ • y') = ze (w.1⁻¹ • y') := funext fun j => by
      have : (ze (v.1⁻¹ • y') j - ze (w.1⁻¹ • y') j) / 2 = 0 := hc (some j)
      linarith
    rw [_root_.mul_inv_rev, inv_inv, mul_smul, ← zi h2, smul_inv_smul]
  obtain ⟨ee, c, c0, h⟩ := edge_mirror (b := b) (a := τ i) (ep := ep) (ka := ka) e0 k0 iA (u := slp X ze y' v i) (u' := slp X ze y v i) (fun k => by
      obtain ⟨c, c0, hc⟩ := m1 k
      exact ⟨c, c0, ext0 fun z => by rw [hA, b1, hc, smul_dotProduct, smul_eq_mul]⟩) (fun r => by
      obtain ⟨c, c0, hc⟩ := m2 r
      exact ⟨c, c0, ext0 fun z => by rw [hA, ← Ee, ← Ee, hc, smul_dotProduct, smul_eq_mul]⟩)
    (o := oo ze y' v w) (o' := oo ze y v w) (e := ev' ze y' v w) (e' := ev' ze y v w) (z := .inl 0) (hf := fun m => .inr (.inl (m, 0))) (id' := fun m => .inr (.inl (m, 1))) (cu := fun m => .inr (.inl (m, 2)))
    (pr := fun m j => .inr (.inr (m, j))) rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun m k => tr i m k) ne
  have ee' : ∀ j, (ze (v.1⁻¹ • y) j + ze (w.1⁻¹ • y) j) / 2 = (ze (v.1⁻¹ • y') j + ze (w.1⁻¹ • y') j) / 2 := fun j => congrFun ee (some j)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    have o1 : ∀ j, (ze (v.1⁻¹ • y) j - ze (w.1⁻¹ • y) j) / 2 = (ze (v.1⁻¹ • y') j - ze (w.1⁻¹ • y') j) / 2 := fun j => congrFun h1 (some j)
    refine ⟨smul_left_cancel _ (zi (funext fun j => by have := o1 j; have := ee' j; linarith) : v.1⁻¹ • y = v.1⁻¹ • y'), c, c0, fun z => ?_⟩
    ext a
    have := hA (Pi.single a 1) z
    rw [h2] at this
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_dotProduct, single_one_dotProduct] at this
    exact this.symm
  · right
    have o1 : ∀ j, (ze (v.1⁻¹ • y) j - ze (w.1⁻¹ • y) j) / 2 = -((ze (v.1⁻¹ • y') j - ze (w.1⁻¹ • y') j) / 2) := fun j => congrFun h1 (some j)
    have q : v.2 = w.2 := sg_zero (by have : sg v.2 w.2 = -sg v.2 w.2 := congrFun h1 none; linarith)
    have g1 : sh (w.1 * v.1⁻¹) v = w := Prod.ext (inv_mul_cancel_right _ _) q
    refine ⟨w.1 * v.1⁻¹, g1, ?_, c, c0, fun z => ?_⟩
    · have : w.1⁻¹ • y' = v.1⁻¹ • y := zi (funext fun j => by have := o1 j; have := ee' j; linarith)
      rw [mul_smul, ← this, smul_inv_smul]
    · have fb : ∀ t, flp b t ⬝ᵥ z = t ⬝ᵥ T (w.1 * v.1⁻¹) z := by
        obtain ⟨g2, g3⟩ := fl_inv X cc g1
        have key : ∀ i', flp b (b i') ⬝ᵥ z = b i' ⬝ᵥ T (w.1 * v.1⁻¹) z := by
          rintro (k | (_ | _))
          · rw [flp, Basis.constr_basis]; show b (.inl k) ⬝ᵥ z = _
            rw [b1]
            have : X.c v (i.succAbove k) = (w.1 * v.1⁻¹) • X.c v (i.succAbove k) := by rw [← cc, g1, hw, X.f1 v i _ (Fin.succAbove_ne _ _)]
            conv_rhs => rw [this, hH]
          · rw [flp, Basis.constr_basis]; show b (.inr false) ⬝ᵥ z = _
            rw [b2, hs]
          · rw [flp, Basis.constr_basis]; show (-b (.inr true)) ⬝ᵥ z = _
            rw [b3, ← tau_fl]
            have h := tau_sh cc R hH hs (w.1 * v.1⁻¹) (X.fl v i) i z
            rw [g2] at h; exact h.symm
        intro t
        have : (dotProductBilin ℝ ℝ).flip z ∘ₗ flp b = (dotProductBilin ℝ ℝ).flip (T (w.1 * v.1⁻¹) z) := b.ext fun i' => key i'
        exact LinearMap.congr_fun this t
      ext a
      have := hA (Pi.single a 1) z
      rw [h2, LinearMap.smul_apply, smul_dotProduct, fb] at this
      simp only [single_one_dotProduct] at this
      exact this.symm

end

end PT4.Syd
