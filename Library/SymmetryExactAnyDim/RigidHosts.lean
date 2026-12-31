/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.Hosts
public import Library.SymmetryExactAnyDim.RigidClause

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The hosts at all corners with one rigid orbit.
The hosts at q /= q0 are taken first, with n q vertices; then the host at q0 for B = the sum of n over all corners and k = |G|.

Notes on the statements. No cited theorem.

=== STATEMENTS
* hostsCG : The hosts at all corners with one rigid orbit.
* hostsBG : The hosts at the corners (1,q)
-/

/-! # Symmetry exact any dim: rigid hosts

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Syd

open PT4.Dm PT4.Dm.Ct PT4.Fp PT4.Fdm

open PT4.Pa (iv iv_mul mul_iv eqm eqm_apply)

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.iv RQ rq_rat reg_rq)

section

variable {D : ℕ} {N G Q ν st : Type} [Group G] [MulAction G N] [Fintype N] [Fintype G] [Fintype Q] [Fintype ν] [Fintype st] {X : SCmb D N (G × Q)} (cc : ∀ g v i, X.c (sh g v) i = g • X.c v i)
  {H : N → EV (D + 2)} {s : EV (D + 2)} {u : G × Q → EV (D + 2)} (R : SRl X H s u) {T : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2)} (hH : ∀ g n y, H (g • n) ⬝ᵥ T g y = H n ⬝ᵥ y) (hs : ∀ g y, s ⬝ᵥ T g y = s ⬝ᵥ y)
  (hT : ∀ g g' z, T (g * g') z = T g (T g' z))
  {E0 H0 : Finset (MvPolynomial st ℚ)} (ne : (Basic E0 H0).Nonempty) [MulAction G (Basic E0 H0)] (ar : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i)
  {ze : Basic E0 H0 → ν → ℝ} (zr : ∀ j, Reg E0 H0 fun y => ze y j) (zb : ∀ y j, |ze y j| ≤ 1)
  {ep ka : ℝ} (Hr : ∀ n a, Reg E0 H0 fun _ => H n a) (sr : ∀ a, Reg E0 H0 fun _ => s a) (ur : ∀ v a, Reg E0 H0 fun _ => u v a) (Tr : ∀ g i a, Reg E0 H0 fun _ => T g (Pi.single i 1) a)

variable {b₀ : Prop}

include R ne ar zr zb Hr sr ur in
/-- the hosts at the corners (1,q) -/
theorem hostsBG (hD : 2 ≤ D) (DH : FamHostG b₀ (D + 2)) : ∃ (δ ep ka : ℝ) (τ : Fin (D + 1) → (Fin 3 ⊕ Mu ν) → Fin D → ℝ), Sml X H s u δ ep ka ∧ (∀ a, Fdm.TabR δ (τ a)) ∧ (∀ a, Trip trS (τ a)) ∧
    ∀ (q : Q) (N0 B' k' : ℕ), FServedG b₀ B' k' E0 H0 N0 (fun _ => cap X H s ep ((1 : G), q)) fun y i => FS X H s u τ ep ka (slp X ze y) (rS X ((1 : G), q) i) := by
  classical
  obtain ⟨δ, τ, h1, h2, h3, -, ε, ε0, good⟩ := good_tabG (trS (ν := ν)) (fun m => (trS_ne m).1) (fun m => (trS_ne m).2) hD DH
  obtain ⟨b, b0, hb⟩ := sml_ex R (h1 0).d0
  obtain ⟨e, he0, heb⟩ := exists_rat_btwn b0
  obtain ⟨ep, hep⟩ : ∃ x : ℝ, x = (e : ℝ) := ⟨_, rfl⟩
  rw [← hep] at he0 heb
  obtain ⟨B, B0, hB'⟩ := bd_ex fun p : (G × Q) × Fin (D + 1) × Fin (D + 2) => tfr X H s u ep p.1 p.2.1 p.2.2
  have hB : ∀ v i a, |tfr X H s u ep v i a| ≤ B := fun v i a => hB' (v, i, a)
  have eB : 0 < ep * (B + 1) := mul_pos he0 (by linarith)
  obtain ⟨k, hk0, hkb⟩ := exists_rat_btwn (lt_min b0 (div_pos ε0 eB))
  obtain ⟨ka, hka⟩ : ∃ x : ℝ, x = (k : ℝ) := ⟨_, rfl⟩
  rw [← hka] at hk0 hkb
  have small : ep * (ka * (B + 1)) < ε := by
    have := (lt_div_iff₀ eB).1 (hkb.trans_le (min_le_right _ _)); linarith
  have er : Reg E0 H0 fun _ => ep := by rw [hep]; exact Reg.const e
  have kr : Reg E0 H0 fun _ => ka := by rw [hka]; exact Reg.const k
  refine ⟨δ, ep, ka, τ, hb ep ka he0 heb.le hk0 (hkb.trans_le (min_le_left _ _)).le, h1, h2, fun q N0 B' k' => ?_⟩
  have hzr : ∀ a, Reg E0 H0 fun _ => hz D a := fun a => by
    refine Fin.lastCases ?_ (fun m => ?_) a
    · rw [hz_l]; have := (Reg.const (-40) : Reg E0 H0 _); simpa using this
    · rw [hz_c]; exact Reg.one
  have F := good st E0 H0 ne N0 B' k' (fun _ => hz D) (pst X H s u τ ze ep ka q) hzr (pst_reg R ar zr Hr sr ur h3 he0 er kr q) (fun y a => by rw [sub_self, abs_zero]; exact ε0) (pst_near zb he0 hk0 ε0 hB small q)
  exact F.gl (M := fun _ => fm X H s ep ((1 : G), q)) (fun _ => fm_det R he0 _) (fun i j => fm_reg Hr sr er _ i j) (fun _ => 1) (fun _ _ => 1) (fun _ => one_pos) (fun _ _ => one_pos) (fun _ y => by
    rw [one_mul, hz_dot, cap_dot]; simp only [fm_c, fm_l]) fun y i z => by rw [one_mul]; exact pst_dot R he0 q y i z

include cc R hH hs hT ar Tr in
set_option maxHeartbeats 1000000 in
/-- the hosts at all corners -/
theorem hostsCG (N0 : ℕ) (q0 : Q) {ep ka : ℝ} {τ : Fin (D + 1) → (Fin 3 ⊕ Mu ν) → Fin D → ℝ} (base : ∀ (q : Q) (N0 B' k' : ℕ), FServedG b₀ B' k' E0 H0 N0 (fun _ => cap X H s ep ((1 : G), q)) fun y i => FS X H s u τ ep ka (slp X ze y) (rS X ((1 : G), q) i)) :
    ∃ (U S : Q → Type) (_ : ∀ q, Fintype (U q)) (_ : ∀ q, Fintype (S q)) (x : ∀ v : G × Q, Basic E0 H0 → U v.2 → EV (D + 2)) (t : ∀ v : G × Q, Basic E0 H0 → S v.2 → EV (D + 2))
      (Z : ∀ v : G × Q, Option (Fin (D + 1) ⊕ Fin (D + 1) × (Fin 3 ⊕ Mu ν)) ⊕ S v.2 → U v.2 → Prop),
      (∀ q, N0 ≤ Fintype.card (U q)) ∧ Hst (fun y => FS X H s u τ ep ka (slp X ze y)) (fun _ v => cap X H s ep v) (rS X) x t Z ∧ LkS (fun v => S v.2) Z x ∧
      (∀ g v y (w : U v.2), x (sh g v) (g • y) w = T g (x v y w)) ∧ (∀ v w, ∃ κ : Basic E0 H0 → ℝ, (∀ y, 0 < κ y) ∧ ∀ a, (Reg E0 H0 fun y => κ y * x v y w a)) ∧
      (b₀ → ∃ (x0 : Basic E0 H0 → U q0 → EV (D + 2)) (f0 : Basic E0 H0 → S q0 → EV (D + 2)) (n : Q → ℕ), RigC x0 f0 (∑ v : G × Q, n v.2) (Fintype.card G) ∧ (∀ q, q ≠ q0 → Fintype.card (U q) = n q) ∧
        (∀ (a : G) y w, x (a, q0) y w = T a (x0 (a⁻¹ • y) w)) ∧ ∀ (a : G) y σ, ∃ c : ℝ, 0 < c ∧ ∀ z, t (a, q0) y σ ⬝ᵥ z = c * (f0 (a⁻¹ • y) σ ⬝ᵥ (T a).symm z)) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : Q → ℕ, ∀ q, FServedE E0 H0 N0 (fun _ => cap X H s ep ((1 : G), q)) (fun y i => FS X H s u τ ep ka (slp X ze y) (rS X ((1 : G), q) i)) fun U _ _ _ _ => Nat.card U = n q := by
    choose U S fU fS x f Z hN g1 g2 g3 g4 g5 g6 using fun q => base q N0 0 0
    exact ⟨fun q => Nat.card (U q), fun q => ⟨U q, S q, fU q, fS q, x q, f q, Z q, hN q, g1 q, g2 q, g3 q, g4 q, g5 q, (g6 q).1, rfl⟩⟩
  have base2 : ∀ q, FServedE E0 H0 N0 (fun _ => cap X H s ep ((1 : G), q)) (fun y i => FS X H s u τ ep ka (slp X ze y) (rS X ((1 : G), q) i)) fun U _ _ x f => (q ≠ q0 → Nat.card U = n q) ∧ (b₀ → q = q0 → RigC x f (∑ v : G × Q, n v.2) (Fintype.card G)) := fun q => by
    by_cases e : q = q0
    · obtain ⟨U, S, fU, fS, x, f, Z, a0, a1, a2, a3, a4, a5, a6, a7⟩ := base q N0 (∑ v : G × Q, n v.2) (Fintype.card G)
      exact ⟨U, S, fU, fS, x, f, Z, a0, a1, a2, a3, a4, a5, a6, fun h => absurd e h, fun hb _ => a7 hb⟩
    · obtain ⟨U, S, fU, fS, x, f, Z, a0, a1, a2, a3, a4, a5, a6, a7⟩ := hn q
      exact ⟨U, S, fU, fS, x, f, Z, a0, a1, a2, a3, a4, a5, a6, fun _ => a7, fun _ h => absurd h e⟩
  choose U S fU fS x f Z hN g1 g2 g3 g4 g5 g6 g7 g8 using base2
  -- the images
  have key := fun v : G × Q => gl_core (K := Basic E0 H0) (h := fun _ => cap X H s ep v) (h' := fun _ => cap X H s ep ((1 : G), v.2)) (p := fun y i => FS X H s u τ ep ka (slp X ze y) (rS X v i))
    (p' := fun y i => FS X H s u τ ep ka (slp X ze (v.1⁻¹ • y)) (rS X ((1 : G), v.2) i)) (x := fun y => x v.2 (v.1⁻¹ • y)) (s := fun y => f v.2 (v.1⁻¹ • y)) (Z := Z v.2) (fun y => g1 v.2 _) (fun y => g2 v.2 _) (fun y => g3 v.2 _)
    (fun _ => (T v.1).symm) (fun _ => 1) (fun _ _ => 1) (fun _ => one_pos) (fun _ _ => one_pos) (fun y z => by
      have := cap_sh cc R hH hs (ep := ep) v.1 ((1 : G), v.2) ((T v.1).symm z)
      rw [LinearEquiv.apply_symm_apply, show sh v.1 ((1 : G), v.2) = v from Prod.ext (mul_one _) rfl] at this
      rw [one_mul]; exact this) fun y i z => by
      have := FS_sh cc R hH hs (ze := ze) (τ := τ) (ep := ep) (ka := ka) v.1 (v.1⁻¹ • y) ((1 : G), v.2) i ((T v.1).symm z)
      rw [LinearEquiv.apply_symm_apply, show sh v.1 ((1 : G), v.2) = v from Prod.ext (mul_one _) rfl, smul_inv_smul] at this
      rw [one_mul]; exact this
  choose t k1 k2 k3 using key
  refine ⟨U, S, fU, fS, fun v y w => T v.1 (x v.2 (v.1⁻¹ • y) w), t, fun v => Z v.2, hN, ⟨k1, k2, fun v y => k3 v y, fun v => g4 v.2⟩, fun v w t' ht => ?_, fun g v y w => ?_, fun v w => ?_, fun hb => ⟨x q0, f q0, n, g8 q0 hb rfl, fun q hq => by rw [← Nat.card_eq_fintype_card]; exact g7 q hq, fun _ _ _ => rfl, fun a y σ => ?_⟩⟩
  · obtain ⟨y, Ψ, c, hc, -⟩ := g6 v.2 w t' ht
    refine ⟨v.1 • y, (T v.1).symm.trans Ψ, c, fun w' => ⟨(hc w').1, ?_⟩⟩
    show _ = c w' • Ψ ((T v.1).symm (T v.1 (x v.2 (v.1⁻¹ • v.1 • y) w')))
    rw [LinearEquiv.symm_apply_apply, inv_smul_smul]; exact (hc w').2
  · show T (g * v.1) (x v.2 ((g * v.1)⁻¹ • g • y) w) = T g (T v.1 (x v.2 (v.1⁻¹ • y) w))
    rw [hT, smul_smul, _root_.mul_inv_rev, inv_mul_cancel_right]
  · obtain ⟨κ, κ0, hκ⟩ := g5 v.2 w
    refine ⟨fun y => κ (v.1⁻¹ • y), fun y => κ0 _, fun a => ?_⟩
    have e1 : ∀ z : EV (D + 2), T v.1 z a = ∑ i, z i * T v.1 (Pi.single i 1) a := fun z => by
      conv_lhs => rw [show z = ∑ i, z i • (Pi.single i 1 : EV (D + 2)) from by ext j; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum, Finset.sum_apply]; simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    have e2 : (fun y : Basic E0 H0 => κ (v.1⁻¹ • y) * T v.1 (x v.2 (v.1⁻¹ • y) w) a) = fun y => ∑ i, κ (v.1⁻¹ • y) * x v.2 (v.1⁻¹ • y) w i * T v.1 (Pi.single i 1) a := funext fun y => by
      rw [e1, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    show Reg E0 H0 fun y => κ (v.1⁻¹ • y) * T v.1 (x v.2 (v.1⁻¹ • y) w) a
    rw [e2]
    exact Reg.sum _ fun i => (reg_comp (hκ i) (ar v.1⁻¹)).mul (Tr v.1 i a)
  · exact hid_mul ((T a).symm) (g1 q0 (a⁻¹ • y)) (k1 (a, q0) y) (fun g u => (k2 (a, q0) y g u).trans (g2 q0 (a⁻¹ • y) g u).symm) (.inr σ)

end

end PT4.Syd
