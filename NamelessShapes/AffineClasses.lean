/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.ProjectiveStabilizer
public import NamelessShapes.BasicMaps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Hand proof and fidelity statement

Realizations up to affine maps

=== HAND PROOF
Let `x_a(y)` be the vertices of `W(y)` minus their mean `c(y)`. For `u` in `ℝ^d` let `M = max_a (-⟨u, x_a⟩)`; since the `x_a` have the sum `0`, `M ≥ 0`. Let `u' = u/(1 + M)`. Then `1 + ⟨u', x_a⟩ > 0`, and `u ↦ u'` is a bijection of `ℝ^d` onto the set of all `u'` with this property; its inverse is `u' ↦ u'/(1 - M(u'))`. Let `F(y,u)` be the realization with the vertices `x_a/(1 + ⟨u', x_a⟩)`, a projective image of `W(y)`.
Each realization `w` is affinely equivalent to exactly one `F(y,u)`: `y` is its class. Let `g` be the linear map with `g(1, W(y)_a) = ℓ_a (1, w_a)` and `Σ ℓ_a` equal to the number of the vertices. It is unique by the clause on the named vertices. The first coordinate of `g` is an affine function with the value `1` at `c(y)`, so it is `1 + ⟨u', x - c(y)⟩`, and the other coordinates show that `w` is an affine image of `F(y,u)`. If two `F(y,u)`, `F(y,u_2)` are affinely
equivalent, the clause gives `u' = u'_2`.
Continuity: `(g, ℓ)` is the only solution of a system of linear equations whose coefficients depend continuously on `w`; so it depends continuously on `w` (`solution_continuous`).
Equivariance: `ρ(h)` carries `x_a(y)` to `x_(s(h) a)(h y)` and is an isometry, so `M` is invariant and `ρ(h) F(y,u) = F(h y, ρ(h) u)` with the names changed by `s(h)`.

=== FIDELITY
`AffineSpace v`: the realizations of the polytope, two being equivalent if a bijective affine map carries each named vertex to the vertex with the same name, with the quotient topology. The hypotheses are the conclusion of Theorem D (`IsEquivariant`) and the clause `NamesDetermine`. Conclusion: a homeomorphism `Ψ` to `S × ℝ^d` whose first component is `Θ` of the class with names, such that a renaming by `s(h)` becomes `(y, u) ↦ (h y, ρ(h) u)`.
Without the clause the statement is false: all realizations of a simplex are affinely equivalent.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `affine_classes` WEAKER: the first sentence is the same; missing: the last sentence, on the space modulo all affine maps and its strong deformation retract `S/G`.
-/


open Set Topology

namespace NamelessShapes.Reflections

open NamelessShapes.Challenge NamelessShapes.Solution

/-! ### solutions of linear systems depend continuously on the system -/

theorem solution_continuous {X E F : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : X → E →L[ℝ] F) (hA : ∀ e, Continuous fun x => A x e) (inj : ∀ x e, A x e = 0 → e = 0) (z : X → E) (b : X → F) (hb : Continuous b) (hz : ∀ x, A x (z x) = b x) : Continuous z := by
  have cA : Continuous A := continuous_clm_apply.2 hA
  refine continuous_iff_continuousAt.2 fun x0 => ?_
  obtain ⟨K, K0, hK⟩ := (A x0).toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot'.2 fun e he => inj x0 e he)
  have K0' : (0 : ℝ) < K := K0
  have lo : ∀ e, ‖e‖ ≤ K * ‖A x0 e‖ := fun e => by
    have := hK.le_mul_dist e 0
    rw [map_zero, dist_zero_right, dist_zero_right] at this; exact this
  have near : ∀ᶠ x in 𝓝 x0, ‖A x - A x0‖ < 1 / (2 * K) := by
    have : Filter.Tendsto (fun x => ‖A x - A x0‖) (𝓝 x0) (𝓝 0) := by
      have := ((cA.sub continuous_const).norm (f := fun x => A x - A x0)).tendsto x0
      simpa using this
    exact this.eventually_lt_const (by positivity)
  have bd : ∀ᶠ x in 𝓝 x0, ‖z x - z x0‖ ≤ 2 * K * ‖b x - A x (z x0)‖ := near.mono fun x hx => by
    have h1 := lo (z x - z x0)
    have h2 : A x0 (z x - z x0) = (b x - A x (z x0)) - (A x - A x0) (z x - z x0) := by
      rw [← hz x]; simp only [map_sub, sub_apply]; abel
    have h3 : ‖A x0 (z x - z x0)‖ ≤ ‖b x - A x (z x0)‖ + 1 / (2 * K) * ‖z x - z x0‖ := by
      rw [h2]
      exact (norm_sub_le _ _).trans (add_le_add_right ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hx.le (norm_nonneg _))) _)
    have h4 : (K : ℝ) * (1 / (2 * K) * ‖z x - z x0‖) = ‖z x - z x0‖ / 2 := by field_simp
    have h5 := mul_le_mul_of_nonneg_left h3 K0'.le
    rw [mul_add, h4] at h5
    linarith
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) bd ?_
  have h6 : Continuous fun x => 2 * K * ‖b x - A x (z x0)‖ := continuous_const.mul (hb.sub (hA _)).norm
  have := h6.tendsto x0
  rwa [hz, sub_self, norm_zero, mul_zero] at this

/-! ### affine classes -/
section aff

variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ}

/-- two realizations are affinely equivalent, with the names of the vertices -/
def AffEq (w w' : Realization v) : Prop := ∃ (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (t : Fin d → ℝ), Function.Bijective L ∧ ∀ a, w'.1 a = L (w.1 a) + t

/-- the space of the affine classes of realizations, with names -/
abbrev AffineSpace (v : V → Fin d → ℝ) : Type := Quot (AffEq (v := v))

theorem affEq_equiv : Equivalence (AffEq (v := v)) where
  refl w := ⟨LinearMap.id, 0, Function.bijective_id, fun a => by simp⟩
  symm := by
    rintro w w' ⟨L, t, hL, h⟩
    let e := LinearEquiv.ofBijective L hL
    refine ⟨e.symm.toLinearMap, -e.symm t, e.symm.bijective, fun a => ?_⟩
    have : L (w.1 a) = e (w.1 a) := rfl
    rw [h a, this]; simp
  trans := by
    rintro w w' w'' ⟨L, t, hL, h⟩ ⟨L', t', hL', h'⟩
    exact ⟨L' ∘ₗ L, L' t + t', hL'.comp hL, fun a => by rw [h', h, map_add, add_assoc]; rfl⟩

/-- the projective map `(t, x) ↦ (t + β (x - t c), x - t c)` -/
def shear (β : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : Fin d → ℝ) : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ)) where
  toFun p := (p.1 + β (p.2 - p.1 • c), p.2 - p.1 • c)
  map_add' p q := by
    have : (p + q).2 - (p + q).1 • c = (p.2 - p.1 • c) + (q.2 - q.1 • c) := by rw [Prod.snd_add, Prod.fst_add, add_smul]; abel
    rw [this, map_add]; exact Prod.ext (by simp only [Prod.fst_add]; ring) rfl
  map_smul' r p := by
    have : (r • p).2 - (r • p).1 • c = r • (p.2 - p.1 • c) := by rw [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_smul, smul_sub]
    rw [this, map_smul]; exact Prod.ext (by simp only [Prod.smul_fst, smul_eq_mul, RingHom.id_apply]; ring) rfl
  invFun q := (q.1 - β q.2, q.2 + (q.1 - β q.2) • c)
  left_inv p := by simp
  right_inv q := by simp

/-- the inner product with `u` -/
noncomputable def ip (u : EuclideanSpace ℝ (Fin d)) : (Fin d → ℝ) →ₗ[ℝ] ℝ := (innerₛₗ ℝ u).comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap

theorem ip_apply (u : EuclideanSpace ℝ (Fin d)) (x : Fin d → ℝ) : ip u x = inner ℝ u (point x) := rfl

variable [Fintype V] [Nonempty V]

/-- the mean of the vertices -/
noncomputable def cen (w : V → Fin d → ℝ) : Fin d → ℝ := (Fintype.card V : ℝ)⁻¹ • ∑ a, w a

omit [Nonempty V] in
theorem cen_sum [Nonempty V] (w : V → Fin d → ℝ) : ∑ a, (w a - cen w) = 0 := by
  have : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, cen, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ this, one_smul, sub_self]

/-- the largest value of `-⟨u, x_a⟩`, where `x_a` is the vertex minus the mean -/
noncomputable def mx (w : V → Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun a => -(ip u (w a - cen w))

theorem le_mx (w : V → Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) (a : V) : -(ip u (w a - cen w)) ≤ mx w u := Finset.le_sup' (fun a => -(ip u (w a - cen w))) (Finset.mem_univ a)

theorem mx_nonneg (w : V → Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) : 0 ≤ mx w u := by
  by_contra q
  push Not at q
  have h1 : ∑ a, ip u (w a - cen w) = 0 := by rw [← map_sum, cen_sum, map_zero]
  have h2 : 0 < ∑ a, ip u (w a - cen w) := Finset.sum_pos (fun a _ => by have := le_mx w u a; linarith) Finset.univ_nonempty
  linarith

theorem mx_smul (w : V → Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) : mx w (r • u) = r * mx w u := by
  have e : ∀ a, ip (r • u) (w a - cen w) = r * ip u (w a - cen w) := fun a => by rw [ip_apply, ip_apply, inner_smul_left]; rfl
  refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) ?_
  · rw [e, ← mul_neg]; exact mul_le_mul_of_nonneg_left (le_mx w u a) hr
  · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun a => -(ip u (w a - cen w))
    have : mx w u = -(ip u (w a - cen w)) := ha
    rw [this, mul_neg, ← e]; exact le_mx w _ a

/-- the point of the polar body -/
noncomputable def pol (w : V → Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := (1 + mx w u)⁻¹ • u

theorem pol_pos (w : V → Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) (a : V) : 0 < 1 + ip (pol w u) (w a - cen w) := by
  have h0 := mx_nonneg w u
  have h1 := le_mx w u a
  have h2 : ip (pol w u) (w a - cen w) = (1 + mx w u)⁻¹ * ip u (w a - cen w) := by rw [pol, ip_apply, ip_apply, inner_smul_left]; rfl
  rw [h2]
  have : (0 : ℝ) < 1 + mx w u := by linarith
  have h3 : 1 + (1 + mx w u)⁻¹ * ip u (w a - cen w) = (1 + mx w u)⁻¹ * (1 + mx w u + ip u (w a - cen w)) := by field_simp
  rw [h3]; exact mul_pos (inv_pos.2 this) (by linarith)

theorem pol_inj (w : V → Fin d → ℝ) : Function.Injective (pol w) := fun u u' h => by
  have a0 := mx_nonneg w u; have a1 := mx_nonneg w u'
  have p0 : (0 : ℝ) < 1 + mx w u := by linarith
  have p1 : (0 : ℝ) < 1 + mx w u' := by linarith
  have e := congrArg (mx w) h
  rw [pol, pol, mx_smul _ _ (inv_pos.2 p0).le, mx_smul _ _ (inv_pos.2 p1).le] at e
  have e2 : mx w u = mx w u' := by field_simp at e; linarith
  rw [pol, pol, e2] at h
  exact smul_right_injective _ (inv_pos.2 p1).ne' h

theorem pol_surj (w : V → Fin d → ℝ) (u' : EuclideanSpace ℝ (Fin d)) (h : ∀ a, 0 < 1 + ip u' (w a - cen w)) : mx w u' < 1 ∧ pol w ((1 - mx w u')⁻¹ • u') = u' := by
  have h1 : mx w u' < 1 := (Finset.sup'_lt_iff _).2 fun a _ => by have := h a; linarith
  have p : (0 : ℝ) < 1 - mx w u' := by linarith
  refine ⟨h1, ?_⟩
  rw [pol, mx_smul _ _ (inv_pos.2 p).le, smul_smul]
  have : (1 + (1 - mx w u')⁻¹ * mx w u')⁻¹ * (1 - mx w u')⁻¹ = 1 := by
    have : 1 + (1 - mx w u')⁻¹ * mx w u' = (1 - mx w u')⁻¹ := by field_simp; ring
    rw [this, inv_mul_cancel₀ (inv_pos.2 p).ne']
  rw [this, one_smul]

/-- the vertices of the affine model -/
noncomputable def mdl (w : V → Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) : V → Fin d → ℝ := fun a => (1 + ip (pol w u) (w a - cen w))⁻¹ • (w a - cen w)

theorem mdl_shear (w : V → Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) (a : V) : shear (ip (pol w u)) (cen w) (1, w a) = (1 + ip (pol w u) (w a - cen w)) • ((1, mdl w u a) : ℝ × (Fin d → ℝ)) := by
  have := (pol_pos w u a).ne'
  show ((1 : ℝ) + ip (pol w u) (w a - (1 : ℝ) • cen w), w a - (1 : ℝ) • cen w) = _
  rw [one_smul]
  refine Prod.ext (by simp) ?_
  show _ = (1 + ip (pol w u) (w a - cen w)) • mdl w u a
  rw [mdl, smul_smul, mul_inv_cancel₀ this, one_smul]

theorem mdl_iso (w : V → Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) : PU6.IsProjIso w (mdl w u) (Equiv.refl V) := ⟨_, _, fun a => ⟨pol_pos w u a, mdl_shear w u a⟩⟩

/-- the affine model as a realization -/
noncomputable def model (w : Realization v) (u : EuclideanSpace ℝ (Fin d)) : Realization v := ⟨mdl w.1 u, PT4.Face.proj_polytope w.2.1 (mdl_iso w.1 u), fun Z => by
  have h5 := w.2.2 Z
  have h6 := PT4.G.proj_comb' (mdl_iso w.1 u) Z
  simp only [Equiv.coe_refl, Set.image_id] at h5 h6 ⊢
  exact h5.trans h6⟩

theorem model_cls (w : Realization v) (u : EuclideanSpace ℝ (Fin d)) : cls (model w u) = cls w := (Quot.sound (mdl_iso w.1 u) : cls w = cls (model w u)).symm

omit [Fintype V] [Nonempty V] in
theorem affEq_cls {w w' : Realization v} (h : AffEq w w') : cls w = cls w' := by
  obtain ⟨L, t, hL, h⟩ := h
  let e := LinearEquiv.ofBijective L hL
  refine Quot.sound ⟨(shear (d := d) 0 (-e.symm t)).trans (LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) e), fun _ => 1, fun a => ⟨one_pos, ?_⟩⟩
  refine Prod.ext (by simp [shear]) ?_
  show e (w.1 a - (1 : ℝ) • -e.symm t) = (1 : ℝ) • w'.1 a
  rw [one_smul, one_smul, h a, sub_neg_eq_add, map_add, e.apply_symm_apply]; rfl

/-- **Uniqueness.** -/
theorem model_inj (D : NamesDetermine v) (w : Realization v) {u u' : EuclideanSpace ℝ (Fin d)} (h : AffEq (model w u) (model w u')) : u = u' := by
  classical
  obtain ⟨L, t, hL, h⟩ := h
  let Lh : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ)) := LinearMap.prod (LinearMap.fst ℝ ℝ _) (L.comp (LinearMap.snd ℝ ℝ _) + (LinearMap.fst ℝ ℝ (Fin d → ℝ)).smulRight t)
  have Lv : ∀ p, Lh p = (p.1, L p.2 + p.1 • t) := fun p => rfl
  let g := shear (ip (pol w.1 u)) (cen w.1)
  let g' := shear (ip (pol w.1 u')) (cen w.1)
  obtain ⟨c, hc⟩ := D w (g'.symm.toLinearMap ∘ₗ Lh ∘ₗ g.toLinearMap) (fun a => (1 + ip (pol w.1 u) (w.1 a - cen w.1)) * (1 + ip (pol w.1 u') (w.1 a - cen w.1))⁻¹) fun a => by
    show g'.symm (Lh (g (1, w.1 a))) = _
    rw [LinearEquiv.symm_apply_eq, map_smul]
    have h1 : g (1, w.1 a) = _ := mdl_shear w.1 u a
    have h2 : g' (1, w.1 a) = _ := mdl_shear w.1 u' a
    have h3 : mdl w.1 u' a = L (mdl w.1 u a) + t := h a
    rw [h1, h2, map_smul, Lv, smul_smul, mul_assoc, inv_mul_cancel₀ (pol_pos w.1 u' a).ne', mul_one, h3]; simp
  have hc : ∀ p, Lh (g p) = c • g' p := fun p => by
    have h1 : g'.symm (Lh (g p)) = c • p := hc p
    rw [LinearEquiv.symm_apply_eq, map_smul] at h1; exact h1
  have h1 : ∀ p, (g p).1 = c * (g' p).1 := fun p => congrArg Prod.fst (hc p)
  have c1 : c = 1 := by
    have : (1 : ℝ) + ip (pol w.1 u) (cen w.1 - (1 : ℝ) • cen w.1) = c * (1 + ip (pol w.1 u') (cen w.1 - (1 : ℝ) • cen w.1)) := h1 (1, cen w.1)
    rw [one_smul, sub_self, map_zero, map_zero, add_zero, mul_one] at this; exact this.symm
  refine pol_inj w.1 (ext_inner_right ℝ fun z => ?_)
  have h2 : (0 : ℝ) + ip (pol w.1 u) (z.ofLp - (0 : ℝ) • cen w.1) = c * (0 + ip (pol w.1 u') (z.ofLp - (0 : ℝ) • cen w.1)) := h1 (0, z.ofLp)
  rw [zero_smul, sub_zero, zero_add, zero_add, c1, one_mul] at h2
  exact h2

/-- a linear map that carries `(1, w_a)` to `ℓ_a (1, w'_a)` with `ℓ_a > 0` and the sum of the `ℓ_a` equal to their number: it gives the affine model -/
theorem model_of_map (w w' : Realization v) (g : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ))) (l : V → ℝ) (l0 : ∀ a, 0 < l a) (hg : ∀ a, g (1, w.1 a) = l a • (1, w'.1 a)) (hl : ∑ a, l a = Fintype.card V)
    (u' : EuclideanSpace ℝ (Fin d)) (hu : ∀ x, ip u' x = (g (0, x)).1) : (∀ a, 0 < 1 + ip u' (w.1 a - cen w.1)) ∧ AffEq (model w ((1 - mx w.1 u')⁻¹ • u')) w' := by
  have N0 : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have g1 : (g (1, cen w.1)).1 = 1 := by
    have e : ((1, cen w.1) : ℝ × (Fin d → ℝ)) = (Fintype.card V : ℝ)⁻¹ • ∑ a, ((1, w.1 a) : ℝ × (Fin d → ℝ)) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.smul_fst, Prod.fst_sum]; simp [N0]
      · rw [Prod.smul_snd, Prod.snd_sum]; rfl
    rw [e, map_smul, map_sum, Prod.smul_fst, Prod.fst_sum]
    simp only [hg, Prod.smul_fst, smul_eq_mul, mul_one]
    rw [hl, inv_mul_cancel₀ N0]
  have sp : ∀ a, g (1, w.1 a) = g (1, cen w.1) + g (0, w.1 a - cen w.1) := fun a => by rw [← map_add]; congr 1; exact Prod.ext (by simp) (by simp)
  have la : ∀ a, l a = 1 + ip u' (w.1 a - cen w.1) := fun a => by
    have h1 := congrArg Prod.fst (hg a)
    rw [sp, Prod.fst_add, g1, ← hu] at h1
    simpa using h1.symm
  have pos : ∀ a, 0 < 1 + ip u' (w.1 a - cen w.1) := fun a => by rw [← la]; exact l0 a
  refine ⟨pos, ?_⟩
  obtain ⟨-, hp⟩ := pol_surj w.1 u' pos
  let b := (g (1, cen w.1)).2
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := (LinearMap.snd ℝ ℝ _).comp (g.comp (LinearMap.inr ℝ ℝ _)) - (ip u').smulRight b
  have Lv : ∀ x, L x = (g (0, x)).2 - ip u' x • b := fun x => rfl
  have key : ∀ a, w'.1 a = L ((model w ((1 - mx w.1 u')⁻¹ • u')).1 a) + b := fun a => by
    have e : (model w ((1 - mx w.1 u')⁻¹ • u')).1 a = (l a)⁻¹ • (w.1 a - cen w.1) := by
      show (1 + ip (pol w.1 _) (w.1 a - cen w.1))⁻¹ • _ = _
      rw [hp, la]
    have h2 := congrArg Prod.snd (hg a)
    rw [sp, Prod.snd_add] at h2
    have h2 : b + (g (0, w.1 a - cen w.1)).2 = l a • w'.1 a := h2
    have h3 : ip u' (w.1 a - cen w.1) = l a - 1 := by rw [la]; ring
    have l1 := (l0 a).ne'
    rw [e, map_smul, Lv, h3, eq_sub_of_add_eq' h2]
    have : l a • w'.1 a - b - (l a - 1) • b = l a • (w'.1 a - b) := by module
    rw [this, smul_smul, inv_mul_cancel₀ l1, one_smul]; abel
  refine ⟨L, b, ?_, key⟩
  -- the image spans
  have sur : Function.Surjective L := by
    rw [← LinearMap.range_eq_top]
    have h1 := w'.2.1.1
    have h2 : affineSpan ℝ (Set.range w'.1) ≤ AffineSubspace.mk' b (LinearMap.range L) := affineSpan_le.2 (by
      rintro _ ⟨a, rfl⟩
      rw [SetLike.mem_coe, AffineSubspace.mem_mk']
      exact ⟨_, by rw [key a, vsub_eq_sub, add_sub_cancel_right]⟩)
    have h1' : affineSpan ℝ (Set.range w'.1) = ⊤ := h1
    rw [h1', top_le_iff] at h2
    have := congrArg AffineSubspace.direction h2
    rwa [AffineSubspace.direction_mk', AffineSubspace.direction_top] at this
  exact ⟨LinearMap.injective_iff_surjective.2 sur, sur⟩

end aff

/-- **Affine realizations.** Let `Θ` and `W` be as in Theorem D, and let the named vertices of each realization determine projective maps. Then the space of the affine classes of realizations with names is
homeomorphic to `S × ℝ^d`, and a change of the names by `s(h)` becomes `(y, u) ↦ (hy, ρ(h) u)`. -/
theorem affine_classes {G : Type} [Group G] {d : ℕ} (ρ : G →* O d) {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} [Finite V] (v : V → Fin d → ℝ) (hv : Challenge.IsPolytope v)
    (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (H : IsEquivariant ρ v s Θ W) (D : NamesDetermine v) :
    ∃ Ψ : AffineSpace v ≃ₜ S × EuclideanSpace ℝ (Fin d), (∀ w, (Ψ (Quot.mk _ w)).1 = Θ (cls w)) ∧
      ∀ (h : G) (w w' : Realization v), IsRenamed (s h : Equiv.Perm V) w w' → Ψ (Quot.mk _ w') = (h • (Ψ (Quot.mk _ w)).1, ρ h (Ψ (Quot.mk _ w)).2) := by
  classical
  cases nonempty_fintype V
  have ne : Nonempty V := by
    by_contra e
    have := not_nonempty_iff.1 e
    have h1 : affineSpan ℝ (Set.range v) = ⊤ := hv.1
    rw [Set.range_eq_empty, AffineSubspace.span_empty] at h1
    exact absurd h1 bot_ne_top
  have Wc : ∀ y, Θ (cls (W y)) = y := fun y => by rw [H.inClass, Θ.apply_symm_apply]
  have N0 : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  -- the map from the class of `W` to `w`, normalized
  have ex : ∀ w : Realization v, ∃ (g : (ℝ × (Fin d → ℝ)) →L[ℝ] (ℝ × (Fin d → ℝ))) (l : V → ℝ), (∀ a, 0 < l a) ∧ (∀ a, g (1, (W (Θ (cls w))).1 a) = l a • (1, w.1 a)) ∧ ∑ a, l a = Fintype.card V := fun w => by
    have h1 : cls (W (Θ (cls w))) = cls w := by rw [H.inClass, Θ.symm_apply_apply]
    obtain ⟨g, k, hk⟩ : PU6.IsProjIso (W (Θ (cls w))).1 w.1 (Equiv.refl V) := Quotient.exact (show PT4.G.cl _ = PT4.G.cl _ from h1)
    have k0 : 0 < ∑ a, k a := Finset.sum_pos (fun a _ => (hk a).1) Finset.univ_nonempty
    let r := (Fintype.card V : ℝ) / ∑ a, k a
    have r0 : 0 < r := div_pos (by exact_mod_cast Fintype.card_pos) k0
    refine ⟨r • LinearMap.toContinuousLinearMap g.toLinearMap, fun a => r * k a, fun a => mul_pos r0 (hk a).1, fun a => ?_, ?_⟩
    · show r • g (1, (W (Θ (cls w))).1 a) = _
      rw [(hk a).2, smul_smul]; rfl
    · rw [← Finset.mul_sum]; exact div_mul_cancel₀ _ k0.ne'
  choose g l l0 hg hl using ex
  have clc : Continuous (cls : Realization v → ShapeSpace v) := continuous_quot_mk
  have yc : Continuous fun w : Realization v => Θ (cls w) := Θ.continuous.comp clc
  have wc : ∀ a, Continuous fun w : Realization v => w.1 a := fun a => (continuous_apply a).comp continuous_subtype_val
  -- continuity by the linear system
  let A : Realization v → (((ℝ × (Fin d → ℝ)) →L[ℝ] (ℝ × (Fin d → ℝ))) × (V → ℝ)) →L[ℝ] ((V → ℝ × (Fin d → ℝ)) × ℝ) := fun w =>
    LinearMap.toContinuousLinearMap
      { toFun := fun p => (fun a => p.1 (1, (W (Θ (cls w))).1 a) - p.2 a • ((1, w.1 a) : ℝ × (Fin d → ℝ)), ∑ a, p.2 a)
        map_add' := fun p q => Prod.ext (funext fun a => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_apply, add_smul]; abel) (by simp [Finset.sum_add_distrib])
        map_smul' := fun r p => Prod.ext (funext fun a => by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_apply, smul_sub, smul_eq_mul, mul_smul, RingHom.id_apply]) (by simp [Finset.mul_sum]) }
  have Av : ∀ w p, A w p = (fun a => p.1 (1, (W (Θ (cls w))).1 a) - p.2 a • ((1, w.1 a) : ℝ × (Fin d → ℝ)), ∑ a, p.2 a) := fun w p => rfl
  have zc : Continuous fun w => (g w, l w) := by
    refine solution_continuous A (fun e => ?_) (fun w p hp => ?_) _ (fun _ => (0, (Fintype.card V : ℝ))) continuous_const fun w => ?_
    · refine Continuous.prodMk (continuous_pi fun a => ?_) continuous_const
      refine (e.1.continuous.comp (continuous_const.prodMk ((continuous_apply a).comp (continuous_subtype_val.comp (H.continuous.comp yc))))).sub ((continuous_const.prodMk (wc a)).const_smul (e.2 a))
    · rw [Av] at hp
      have h1 : ∀ a, p.1 (1, (W (Θ (cls w))).1 a) = p.2 a • ((1, w.1 a) : ℝ × (Fin d → ℝ)) := fun a => sub_eq_zero.1 (congrFun (congrArg Prod.fst hp) a)
      have h2 : ∑ a, p.2 a = 0 := congrArg Prod.snd hp
      obtain ⟨g0, k, hk⟩ : PU6.IsProjIso (W (Θ (cls w))).1 w.1 (Equiv.refl V) := Quotient.exact (show PT4.G.cl _ = PT4.G.cl _ from (show cls (W (Θ (cls w))) = cls w by rw [H.inClass, Θ.symm_apply_apply]))
      obtain ⟨c, hc⟩ := D (W (Θ (cls w))) (g0.symm.toLinearMap ∘ₗ p.1.toLinearMap) (fun a => p.2 a * (k a)⁻¹) fun a => by
        show g0.symm (p.1 (1, (W (Θ (cls w))).1 a)) = _
        rw [h1, LinearEquiv.symm_apply_eq, map_smul, (hk a).2, smul_smul, mul_assoc, inv_mul_cancel₀ (hk a).1.ne', mul_one]; rfl
      have h3 : ∀ z, p.1 z = c • g0 z := fun z => by
        have : g0.symm (p.1 z) = c • z := hc z
        rw [LinearEquiv.symm_apply_eq, map_smul] at this; exact this
      have h4 : ∀ a, p.2 a = c * k a := fun a => by
        have h5 := h1 a
        rw [h3, (hk a).2, smul_smul] at h5
        have := congrArg Prod.fst h5
        simpa using this.symm
      have k0 : 0 < ∑ a, k a := Finset.sum_pos (fun a _ => (hk a).1) Finset.univ_nonempty
      have c0 : c = 0 := by
        simp only [h4, ← Finset.mul_sum] at h2
        exact (mul_eq_zero.1 h2).resolve_right k0.ne'
      exact Prod.ext (ContinuousLinearMap.ext fun z => by rw [h3, c0, zero_smul]; rfl) (funext fun a => by rw [h4, c0, zero_mul]; rfl)
    · rw [Av]; exact Prod.ext (funext fun a => sub_eq_zero.2 (hg w a)) (hl w)
  -- the coordinate in the polar body
  let u' : Realization v → EuclideanSpace ℝ (Fin d) := fun w => WithLp.toLp 2 fun i => (g w (0, Pi.single i 1)).1
  have u'v : ∀ w x, ip (u' w) x = (g w (0, x)).1 := fun w x => by
    have e : ip (u' w) = (LinearMap.fst ℝ ℝ (Fin d → ℝ)).comp ((g w).toLinearMap.comp (LinearMap.inr ℝ ℝ _)) := by
      refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
      show inner ℝ (u' w) (point (Pi.single i 1)) = (g w (0, Pi.single i 1)).1
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [u']
    exact LinearMap.congr_fun e x
  have u'c : Continuous u' := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_fst.comp ((ContinuousLinearMap.apply ℝ (ℝ × (Fin d → ℝ)) ((0, Pi.single i 1) : ℝ × (Fin d → ℝ))).continuous.comp (continuous_fst.comp zc)))
  have M := fun w => model_of_map (W (Θ (cls w))) w (g w).toLinearMap (l w) (l0 w) (hg w) (hl w) (u' w) (u'v w)
  -- continuity of the largest value
  have cenc : ∀ {X : Type} [TopologicalSpace X] (f : X → V → Fin d → ℝ), Continuous f → Continuous fun x => cen (f x) := fun f hf => (continuous_finsetSum Finset.univ fun a _ => (continuous_apply a).comp hf).const_smul ((Fintype.card V : ℝ)⁻¹)
  have ipc : ∀ {X : Type} [TopologicalSpace X] (u : X → EuclideanSpace ℝ (Fin d)) (z : X → Fin d → ℝ), Continuous u → Continuous z → Continuous fun x => ip (u x) (z x) := fun u z hu hz => hu.inner ((PiLp.continuous_toLp 2 _).comp hz)
  have dfc : ∀ {X : Type} [TopologicalSpace X] (f : X → V → Fin d → ℝ), Continuous f → ∀ a, Continuous fun x => f x a - cen (f x) := fun f hf a => ((continuous_apply a).comp hf).sub (cenc f hf)
  have mxc : ∀ {X : Type} [TopologicalSpace X] (f : X → V → Fin d → ℝ) (u : X → EuclideanSpace ℝ (Fin d)), Continuous f → Continuous u → Continuous fun x => mx (f x) (u x) := fun f u hf hu =>
    Continuous.finset_sup'_apply Finset.univ_nonempty fun a _ => (ipc _ _ hu (dfc f hf a)).neg
  let F : S × EuclideanSpace ℝ (Fin d) → Realization v := fun p => model (W p.1) p.2
  let I : Realization v → S × EuclideanSpace ℝ (Fin d) := fun w => (Θ (cls w), (1 - mx (W (Θ (cls w))).1 (u' w))⁻¹ • u' w)
  have FI : ∀ w, AffEq (F (I w)) w := fun w => (M w).2
  have Fy : ∀ p, Θ (cls (F p)) = p.1 := fun p => by rw [model_cls, Wc]
  have Finj : ∀ p q, AffEq (F p) (F q) → p = q := fun p q h => by
    have h1 : p.1 = q.1 := by rw [← Fy p, ← Fy q, affEq_cls h]
    obtain ⟨y, u⟩ := p
    obtain ⟨y', u₂⟩ := q
    obtain rfl : y = y' := h1
    exact Prod.ext rfl (model_inj D (W y) h)
  have IF : ∀ p, I (F p) = p := fun p => Finj _ _ (FI (F p))
  have Iw : ∀ w w', AffEq w w' → I w = I w' := fun w w' h => Finj _ _ (affEq_equiv.trans (affEq_equiv.trans (FI w) h) (affEq_equiv.symm (FI w')))
  have wW : Continuous fun w : Realization v => (W (Θ (cls w))).1 := continuous_subtype_val.comp (H.continuous.comp yc)
  have Ic : Continuous I := yc.prodMk (((continuous_const.sub (mxc _ _ wW u'c)).inv₀ fun w => by
    have := (pol_surj _ _ (M w).1).1
    exact (sub_pos.2 this).ne').smul u'c)
  have Fc : Continuous F := by
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    have f0 : Continuous fun p : S × EuclideanSpace ℝ (Fin d) => (W p.1).1 := continuous_subtype_val.comp (H.continuous.comp continuous_fst)
    have p0 : Continuous fun p : S × EuclideanSpace ℝ (Fin d) => pol (W p.1).1 p.2 := ((continuous_const.add (mxc _ _ f0 continuous_snd)).inv₀ fun p => by
      have := mx_nonneg (W p.1).1 p.2
      show (1 : ℝ) + mx (W p.1).1 p.2 ≠ 0
      positivity).smul continuous_snd
    exact ((continuous_const.add (ipc _ _ p0 (dfc _ f0 a))).inv₀ fun p => (pol_pos _ _ a).ne').smul (dfc _ f0 a)
  let Ψ : AffineSpace v ≃ₜ S × EuclideanSpace ℝ (Fin d) :=
    { toFun := Quot.lift I Iw
      invFun := fun p => Quot.mk _ (F p)
      left_inv := by rintro ⟨w⟩; exact Quot.sound (FI w)
      right_inv := fun p => IF p
      continuous_toFun := continuous_quot_lift _ Ic
      continuous_invFun := continuous_quot_mk.comp Fc }
  refine ⟨Ψ, fun w => rfl, fun h w w' hw => ?_⟩
  -- a change of the names
  show I w' = (h • (I w).1, ρ h (I w).2)
  refine Finj _ _ (affEq_equiv.trans (FI w') ?_)
  obtain ⟨L, t, hL, e⟩ := FI w
  set p := I w
  -- the isometry in coordinates
  let R : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.trans ((ρ h).toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)))
  have Rp : ∀ x, point (R x) = ρ h (point x) := fun x => rfl
  have W1 : ∀ a, (W (h • p.1)).1 ((s h : Equiv.Perm V) a) = R ((W p.1).1 a) := fun a => congrArg WithLp.ofLp (H.isometry h p.1 a).symm
  have c1 : cen (W (h • p.1)).1 = R (cen (W p.1).1) := by
    rw [cen, cen, map_smul, map_sum]
    congr 1
    exact (Fintype.sum_equiv (s h : Equiv.Perm V) _ _ fun a => (W1 a).symm).symm
  have d1 : ∀ a, (W (h • p.1)).1 ((s h : Equiv.Perm V) a) - cen (W (h • p.1)).1 = R ((W p.1).1 a - cen (W p.1).1) := fun a => by rw [W1, c1, map_sub]
  have i1 : ∀ u x, ip (ρ h u) (R x) = ip u x := fun u x => by rw [ip_apply, ip_apply, Rp]; exact (ρ h).inner_map_map u _
  have m1 : ∀ u, mx (W (h • p.1)).1 (ρ h u) = mx (W p.1).1 u := fun u => by
    refine le_antisymm (Finset.sup'_le _ _ fun b _ => ?_) (Finset.sup'_le _ _ fun a _ => ?_)
    · obtain ⟨a, rfl⟩ := (s h : Equiv.Perm V).surjective b
      rw [d1, i1]; exact le_mx _ _ a
    · rw [← i1, ← d1]; exact le_mx _ _ _
  have q1 : ∀ u, pol (W (h • p.1)).1 (ρ h u) = ρ h (pol (W p.1).1 u) := fun u => by rw [pol, pol, m1, map_smul]
  have F1 : ∀ a, (F (h • p.1, ρ h p.2)).1 ((s h : Equiv.Perm V) a) = R ((F p).1 a) := fun a => by
    show mdl (W (h • p.1)).1 (ρ h p.2) ((s h : Equiv.Perm V) a) = R (mdl (W p.1).1 p.2 a)
    rw [mdl, mdl, d1, q1, i1, map_smul]
  refine affEq_equiv.symm ⟨L ∘ₗ R.symm.toLinearMap, t, hL.comp R.symm.bijective, fun b => ?_⟩
  obtain ⟨a, rfl⟩ := (s h : Equiv.Perm V).surjective b
  rw [hw a, e a]
  show _ = L (R.symm ((F (h • p.1, ρ h p.2)).1 _)) + t
  rw [F1, R.symm_apply_apply]

end NamelessShapes.Reflections
