/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.ShapeSpacesAndBasicSets

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Projective maps that preserve the orientation

HAND PROOF. Let P be a d-polytope, d ≥ 1. By `G2_all` there is a continuous section W of the map from the realizations to the shape space with names: W(c) is a realization in the class c. For a realization w let g be a linear bijection that takes w to W([w]) with positive factors. The sign of det g does not depend on g.
Choose names b_0, ..., b_d such that the vectors (1, w_b) form a basis. Then det g times det(w_b) is a positive number times det(W([w])_b). So the sign of det g is that of det(w_b) det(W([w])_b), and it does not change near w. Hence the realizations with a positive sign form an open and closed set.
The map that takes w to its class in the first copy of the shape space if the sign is positive, and to its class in the second copy if the sign is negative, is continuous. It is constant on the classes modulo the maps with positive determinant. The inverse takes c in the first copy to the class of W(c), and c in the second copy to the class of the image of W(c) under the reflection that changes the sign of the first coordinate. It is continuous, because W is.
This proof uses the section W in the place of the vertices a_0, ..., a_d of a flag in the printed proof.

STATEMENTS.
* `oriented_shapes` : for d ≥ 1 and a d-polytope P, the space of the realizations modulo the projective maps that respect the names and preserve the orientation is homeomorphic to two disjoint copies of the shape space with names; the homeomorphism respects the classes, and the reflection in the hyperplane x_0 = 0 exchanges the two copies.

FIDELITY. "Preserves the orientation" means that the linear bijection of ℝ × ℝ^d that gives the map has a positive determinant, as in Question 9.12. `OrientedShapeSpace` has the quotient topology. The hypothesis d ≥ 1 is that of the question; for d = 0 the statement is false. No published theorem is a hypothesis.
Reader verdict (an AI reader who compared the Lean statement with the printed sentences and did not see the proof; `CORRESPONDENCE.md` has the entry, `Readings/README.md` the list): `oriented_shapes` FAITHFUL ON A SMALLER SCOPE: d ≥ 1, and "its sign" is the copy in which the class lies. The determinant of the vertices of a flag, which the print names, is in no theorem.
-/

open Set Topology Module

namespace NamelessShapes.PrintedSentences

open NamelessShapes.Challenge NamelessShapes.Solution

variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ}

/-- A projective map with positive determinant takes `w` to `w'` and keeps the names. -/
def IsOrientedIso (w w' : V → Fin d → ℝ) : Prop :=
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : V → ℝ), 0 < LinearMap.det g.toLinearMap ∧ ∀ i, 0 < k i ∧ g (1, w i) = k i • ((1, w' i) : ℝ × (Fin d → ℝ))

/-- The realizations modulo the projective maps that keep the names and preserve the orientation, with the quotient topology. -/
abbrev OrientedShapeSpace (v : V → Fin d → ℝ) : Type := Quot fun w w' : Realization v => IsOrientedIso w.1 w'.1

/-- The point x with the sign of its first coordinate changed, for d ≥ 1. -/
def mirrorPoint (x : Fin d → ℝ) : Fin d → ℝ := fun k => if (k : ℕ) = 0 then -x k else x k

theorem oriented_symm {w w' : V → Fin d → ℝ} (h : IsOrientedIso w w') : IsOrientedIso w' w := by
  obtain ⟨g, k, hg, hk⟩ := h
  refine ⟨g.symm, fun i => (k i)⁻¹, ?_, fun i => ⟨inv_pos.2 (hk i).1, ?_⟩⟩
  · have : LinearMap.det g.symm.toLinearMap * LinearMap.det g.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]; simp
    exact (pos_iff_pos_of_mul_pos (this ▸ one_pos)).2 hg
  · rw [LinearEquiv.symm_apply_eq, map_smul, (hk i).2, smul_smul, inv_mul_cancel₀ (hk i).1.ne', one_smul]

theorem oriented_trans {w w' w'' : V → Fin d → ℝ} (h : IsOrientedIso w w') (h' : IsOrientedIso w' w'') : IsOrientedIso w w'' := by
  obtain ⟨g, k, hg, hk⟩ := h
  obtain ⟨g', k', hg', hk'⟩ := h'
  refine ⟨g.trans g', fun i => k i * k' i, ?_, fun i => ⟨mul_pos (hk i).1 (hk' i).1, ?_⟩⟩
  · rw [LinearEquiv.coe_trans, LinearMap.det_comp]; exact mul_pos hg' hg
  · rw [LinearEquiv.trans_apply, (hk i).2, map_smul, (hk' i).2, smul_smul]

theorem oriented_refl (w : V → Fin d → ℝ) : IsOrientedIso w w := ⟨LinearEquiv.refl ℝ _, fun _ => 1, by simp, fun i => ⟨one_pos, by simp⟩⟩

theorem oriented_iso {w w' : V → Fin d → ℝ} (h : IsOrientedIso w w') : IsProjIso w w' (Equiv.refl V) := by
  obtain ⟨g, k, -, hk⟩ := h; exact ⟨g, k, hk⟩

/-- The reflection as a linear bijection of ℝ × ℝ^d. -/
def mirrorE (d : ℕ) : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ)) :=
  LinearEquiv.ofInvolutive (LinearMap.prodMap LinearMap.id (Matrix.toLin' (Matrix.diagonal fun k : Fin d => if (k : ℕ) = 0 then (-1 : ℝ) else 1))) fun x => by
    refine Prod.ext rfl (funext fun k => ?_)
    simp only [LinearMap.prodMap_apply, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    split_ifs <;> simp

theorem mirrorE_apply (x : Fin d → ℝ) : mirrorE d (1, x) = (1, mirrorPoint x) := by
  refine Prod.ext rfl (funext fun k => ?_)
  show Matrix.toLin' _ x k = _
  rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  unfold mirrorPoint; by_cases h : (k : ℕ) = 0 <;> simp [h]

theorem mirrorE_det (hd : 1 ≤ d) : LinearMap.det (mirrorE d).toLinearMap = -1 := by
  show LinearMap.det (LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (Matrix.toLin' (Matrix.diagonal fun k : Fin d => if (k : ℕ) = 0 then (-1 : ℝ) else 1))) = -1
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_toLin', Matrix.det_diagonal, Finset.prod_eq_single ⟨0, hd⟩]
  · simp
  · intro b _ hb
    rw [ite_eq_right]; exact fun h => hb (Fin.ext h)
  · simp

theorem mirror_iso (w : V → Fin d → ℝ) : IsProjIso w (fun a => mirrorPoint (w a)) (Equiv.refl V) :=
  ⟨mirrorE d, fun _ => 1, fun i => ⟨one_pos, by rw [mirrorE_apply, one_smul]; rfl⟩⟩

/-- The image of a realization under the reflection. -/
def mirror [Finite V] (w : Realization v) : Realization v :=
  ⟨fun a => mirrorPoint (w.1 a), PT4.GConv.proj_poly w.2.1 (mirror_iso w.1), by
    have h := PT4.G.proj_comb (show PU6.IsProjIso w.1 (fun a => mirrorPoint (w.1 a)) (Equiv.refl V) from mirror_iso w.1)
    exact fun Z => (w.2.2 Z).trans (by have h1 := h Z; simp only [Equiv.coe_refl, image_id] at h1 ⊢; exact h1)⟩

/-- If a projective map with negative determinant takes w to w', then one with positive determinant takes w to the mirror image of w'. -/
theorem oriented_or (hd : 1 ≤ d) {w w' : V → Fin d → ℝ} (h : IsProjIso w w' (Equiv.refl V)) : IsOrientedIso w w' ∨ IsOrientedIso w fun a => mirrorPoint (w' a) := by
  obtain ⟨g, k, hk⟩ := h
  have h0 : LinearMap.det g.toLinearMap ≠ 0 := g.isUnit_det'.ne_zero
  rcases lt_or_gt_of_ne h0 with h | h
  · refine Or.inr ⟨g.trans (mirrorE d), k, ?_, fun i => ⟨(hk i).1, ?_⟩⟩
    · rw [LinearEquiv.coe_trans, LinearMap.det_comp, mirrorE_det hd]; linarith
    · rw [LinearEquiv.trans_apply, (hk i).2, map_smul]; exact congrArg _ (mirrorE_apply _)
  · exact Or.inl ⟨g, k, h, hk⟩

/-- Near each realization w0 a continuous function decides the sign: there are a continuous function D with D(w0) ≠ 0, and for each projective map (g,k) from w to w' the number det(g) D(w) is a positive multiple of D(w').
HAND PROOF. D is the determinant of d + 1 of the vectors (1, w_a) in the basis that these vectors form at w0. -/
theorem sign_function [Finite V] (w0 : Realization v) : ∃ D : (V → Fin d → ℝ) → ℝ, Continuous D ∧ D w0.1 ≠ 0 ∧
    ∀ (w w' : V → Fin d → ℝ) (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : V → ℝ), (∀ i, 0 < k i ∧ g (1, w i) = k i • ((1, w' i) : ℝ × (Fin d → ℝ))) →
      ∃ c : ℝ, 0 < c ∧ LinearMap.det g.toLinearMap * D w = c * D w' := by
  classical
  let h : (V → Fin d → ℝ) → V → ℝ × (Fin d → ℝ) := fun w i => (1, w i)
  have sp : Submodule.span ℝ (range (h w0.1)) = ⊤ := by
    have h1 := PT4.GConv.rk_univ w0.2.1
    rw [PT4.GConv.rk, image_univ] at h1
    exact Submodule.eq_top_of_finrank_eq (h1.trans (PT4Fin.finrank_Eh d).symm)
  obtain ⟨f, f1, f2, f3⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (range (h w0.1))
  choose b hb using f1
  have fe : f = fun i => h w0.1 (b i) := funext fun i => (hb i).symm
  let B := Basis.mk f3 (by rw [f2, sp])
  refine ⟨fun w => B.det fun i => h w (b i), ?_, ?_, fun w w' g k hk => ⟨∏ i, k (b i), Finset.prod_pos fun i _ => (hk _).1, ?_⟩⟩
  · simp only [Basis.det_apply]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    have : Continuous fun x : ℝ × (Fin d → ℝ) => B.repr x i := (LinearMap.continuous_of_finiteDimensional ((Finsupp.lapply i).comp B.repr.toLinearMap))
    exact this.comp (by fun_prop)
  · have : (fun i => h w0.1 (b i)) = B := by rw [← fe]; exact (Basis.coe_mk _ _).symm
    show B.det (fun i => h w0.1 (b i)) ≠ 0
    rw [this, Basis.det_self]; exact one_ne_zero
  · show LinearMap.det g.toLinearMap * B.det (fun i => h w (b i)) = _ * B.det (fun i => h w' (b i))
    rw [← Basis.det_comp]
    have : (g.toLinearMap ∘ fun i => h w (b i)) = fun i => k (b i) • h w' (b i) := funext fun i => (hk (b i)).2
    rw [this, AlternatingMap.map_smul_univ, smul_eq_mul]

/-- **After Question 9.12.** Let d ≥ 1 and let P be a d-polytope. The realizations of P modulo the projective maps that respect the names and preserve the orientation form a space that consists of two disjoint copies of the shape space with names. The homeomorphism H respects the classes, and the reflection x_0 ↦ -x_0 exchanges the two copies.
HAND PROOF. See the head of the file. -/
theorem oriented_shapes [Finite V] (hd : 1 ≤ d) (hv : IsPolytope v) :
    ∃ H : OrientedShapeSpace v ≃ₜ ShapeSpace v ⊕ ShapeSpace v,
      (∀ w : Realization v, H (Quot.mk _ w) = .inl (cls w) ∨ H (Quot.mk _ w) = .inr (cls w)) ∧
      ∀ w w' : Realization v, (∀ a, w'.1 a = mirrorPoint (w.1 a)) → H (Quot.mk _ w') = (H (Quot.mk _ w)).swap := by
  classical
  obtain ⟨ν, S, G, Θ, hI, -, ⟨c1, c2⟩, -, W0, b2, b3⟩ := PT4.G.G2_all d V v hv Empty (fun _ => Empty) (fun _ => 0) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
  -- the continuous section
  let W : ShapeSpace v → Realization v := fun c => W0 (Θ c)
  have W1 : ∀ c, cls (W c) = c := fun c => (b2 (Θ c)).trans (Θ.symm_apply_apply c)
  have Wc : Continuous W := by
    have : Continuous W0 := Continuous.subtype_mk (continuous_pi fun a => continuous_pi fun i => PT4.GConv.reg_continuous continuous_subtype_val (b3 a i)) fun y => (W0 y).2
    exact this.comp c1
  have cc : Continuous (cls (v := v)) := continuous_quot_mk
  have iso : ∀ {w w' : Realization v}, cls w = cls w' → IsProjIso w.1 w'.1 (Equiv.refl V) := fun h => PT4.G.cl_eq.1 h
  let Pos : Realization v → Prop := fun w => IsOrientedIso w.1 (W (cls w)).1
  -- the sign is given by D near each point
  have loc : ∀ D : (V → Fin d → ℝ) → ℝ, (∀ (w w' : V → Fin d → ℝ) (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : V → ℝ), (∀ i, 0 < k i ∧ g (1, w i) = k i • ((1, w' i) : ℝ × (Fin d → ℝ))) →
      ∃ c : ℝ, 0 < c ∧ LinearMap.det g.toLinearMap * D w = c * D w') → ∀ w : Realization v, D w.1 ≠ 0 →
      D w.1 * D (W (cls w)).1 ≠ 0 ∧ (Pos w ↔ 0 < D w.1 * D (W (cls w)).1) := fun D hD w h0 => by
    obtain ⟨g, k, hk⟩ := iso (W1 (cls w)).symm
    have hk : ∀ i, 0 < k i ∧ g (1, w.1 i) = k i • ((1, (W (cls w)).1 i) : ℝ × (Fin d → ℝ)) := hk
    obtain ⟨c, c0, hc⟩ := hD _ _ g k hk
    have g0 : LinearMap.det g.toLinearMap ≠ 0 := g.isUnit_det'.ne_zero
    have sq : LinearMap.det g.toLinearMap * (D w.1 * D w.1) = c * (D w.1 * D (W (cls w)).1) := by rw [← mul_assoc, hc]; ring
    have sq0 : 0 < D w.1 * D w.1 := mul_self_pos.2 h0
    refine ⟨fun h => mul_ne_zero g0 sq0.ne' (by rw [sq, h, mul_zero]), fun ⟨g', k', hg', hk'⟩ => ?_, fun h => ⟨g, k, ?_, hk⟩⟩
    · obtain ⟨c', c0', hc'⟩ := hD _ _ g' k' hk'
      have : LinearMap.det g'.toLinearMap * (D w.1 * D w.1) = c' * (D w.1 * D (W (cls w)).1) := by rw [← mul_assoc, hc']; ring
      exact (pos_iff_pos_of_mul_pos (this ▸ mul_pos hg' sq0)).1 c0'
    · exact (pos_iff_pos_of_mul_pos (sq ▸ mul_pos c0 h)).2 sq0
  have clo : IsClopen {w | Pos w} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro w0 hw0
      obtain ⟨D, Dc, D0, hD⟩ := sign_function w0
      have o : IsOpen {w : Realization v | D w.1 ≠ 0 ∧ D w.1 * D (W (cls w)).1 < 0} :=
        (isOpen_ne_fun (Dc.comp continuous_subtype_val) continuous_const).inter (isOpen_lt ((Dc.comp continuous_subtype_val).mul (Dc.comp (continuous_subtype_val.comp (Wc.comp cc)))) continuous_const)
      refine Filter.mem_of_superset (o.mem_nhds ⟨D0, ?_⟩) fun w hw h => ?_
      · obtain ⟨n0, e⟩ := loc D hD w0 D0
        exact lt_of_le_of_ne (not_lt.1 fun h => hw0 (e.2 h)) n0
      · exact absurd (((loc D hD w hw.1).2).1 h) hw.2.not_gt
    · rw [isOpen_iff_mem_nhds]
      intro w0 hw0
      obtain ⟨D, Dc, D0, hD⟩ := sign_function w0
      have o : IsOpen {w : Realization v | D w.1 ≠ 0 ∧ 0 < D w.1 * D (W (cls w)).1} :=
        (isOpen_ne_fun (Dc.comp continuous_subtype_val) continuous_const).inter (isOpen_lt continuous_const ((Dc.comp continuous_subtype_val).mul (Dc.comp (continuous_subtype_val.comp (Wc.comp cc)))))
      exact Filter.mem_of_superset (o.mem_nhds ⟨D0, ((loc D hD w0 D0).2).1 hw0⟩) fun w hw => ((loc D hD w hw.1).2).2 hw.2
  let F : Realization v → ShapeSpace v ⊕ ShapeSpace v := fun w => if Pos w then .inl (cls w) else .inr (cls w)
  have Fc : Continuous F := continuous_if (fun w hw => by
    have : frontier {w | Pos w} = ∅ := clo.frontier_eq
    rw [this] at hw; exact hw.elim) (continuous_inl.comp cc).continuousOn (continuous_inr.comp cc).continuousOn
  have Fr : ∀ w w' : Realization v, IsOrientedIso w.1 w'.1 → F w = F w' := fun w w' h => by
    have e : cls w = cls w' := Quot.sound (oriented_iso h)
    have p : Pos w ↔ Pos w' := by
      show IsOrientedIso w.1 (W (cls w)).1 ↔ IsOrientedIso w'.1 (W (cls w')).1
      rw [e]; exact ⟨oriented_trans (oriented_symm h), oriented_trans h⟩
    show (if Pos w then _ else _) = if Pos w' then _ else _
    simp only [p, e]
  have mc : Continuous (mirror (v := v)) := Continuous.subtype_mk (continuous_pi fun a => continuous_pi fun i => by
    have h0 : Continuous fun w : Realization v => w.1 a i := (continuous_apply i).comp ((continuous_apply a).comp continuous_subtype_val)
    unfold mirrorPoint
    split_ifs
    · exact h0.neg
    · exact h0) _
  have mcls : ∀ w : Realization v, cls (mirror w) = cls w := fun w => (Quot.sound (mirror_iso w.1)).symm
  -- w and its mirror image have different signs
  have flip : ∀ w : Realization v, IsOrientedIso w.1 (mirror w).1 → False := fun w ⟨g, k, hg, hk⟩ => by
    obtain ⟨D, Dc, D0, hD⟩ := sign_function w
    obtain ⟨c, c0, hc⟩ := hD _ _ g k hk
    obtain ⟨c', c0', hc'⟩ := hD w.1 (mirror w).1 (mirrorE d) (fun _ => 1) fun i => ⟨one_pos, by rw [mirrorE_apply, one_smul]; rfl⟩
    rw [mirrorE_det hd] at hc'
    have h1 : 0 < LinearMap.det g.toLinearMap * (D w.1 * D w.1) := mul_pos hg (mul_self_pos.2 D0)
    have h2 : c' * (LinearMap.det g.toLinearMap * (D w.1 * D w.1)) = -(c * (D w.1 * D w.1)) := by
      calc _ = c' * (LinearMap.det g.toLinearMap * D w.1) * D w.1 := by ring
        _ = c * (c' * D (mirror w).1) * D w.1 := by rw [hc]; ring
        _ = _ := by rw [← hc']; ring
    have h3 := mul_pos c0' h1
    have h4 := mul_pos c0 (mul_self_pos.2 D0)
    linarith
  have mm : ∀ w : Realization v, Pos (mirror w) ↔ ¬ Pos w := fun w => by
    show IsOrientedIso (mirror w).1 (W (cls (mirror w))).1 ↔ ¬ IsOrientedIso w.1 (W (cls w)).1
    rw [mcls]
    constructor
    · intro h h'; exact flip w (oriented_trans h' (oriented_symm h))
    · intro h
      rcases oriented_or hd (iso ((mcls w).trans (W1 (cls w)).symm)) with q | q
      · exact q
      · exfalso; apply h
        have a : IsOrientedIso (mirror w).1 (mirror (W (cls w))).1 := q
        obtain ⟨g, k, hg, hk⟩ := a
        refine ⟨((mirrorE d).trans g).trans (mirrorE d), k, ?_, fun i => ⟨(hk i).1, ?_⟩⟩
        · rw [LinearEquiv.coe_trans, LinearEquiv.coe_trans, LinearMap.det_comp, LinearMap.det_comp, mirrorE_det hd]; linarith
        · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, mirrorE_apply]
          have e1 : g (1, mirrorPoint (w.1 i)) = k i • ((1, mirrorPoint ((W (cls w)).1 i)) : ℝ × (Fin d → ℝ)) := (hk i).2
          rw [e1, map_smul, mirrorE_apply]
          congr 2
          funext j; unfold mirrorPoint; split_ifs <;> simp
  have FW : ∀ c, F (W c) = .inl c := fun c => by
    have : Pos (W c) := by show IsOrientedIso (W c).1 (W (cls (W c))).1; rw [W1]; exact oriented_refl _
    show (if Pos (W c) then _ else _) = _
    rw [ite_eq_left this, W1]
  have Fm : ∀ w, F (mirror w) = (F w).swap := fun w => by
    show (if Pos (mirror w) then _ else _) = Sum.swap (if Pos w then _ else _)
    by_cases h : Pos w
    · rw [ite_eq_right (fun q => (mm w).1 q h), ite_eq_left h, mcls]; rfl
    · rw [ite_eq_left ((mm w).2 h), ite_eq_right h, mcls]; rfl
  let I : ShapeSpace v ⊕ ShapeSpace v → OrientedShapeSpace v := Sum.elim (fun c => Quot.mk _ (W c)) fun c => Quot.mk _ (mirror (W c))
  let H : OrientedShapeSpace v ≃ₜ ShapeSpace v ⊕ ShapeSpace v :=
    { toFun := Quot.lift F Fr
      invFun := I
      left_inv := by
        rintro ⟨w⟩
        show I (if Pos w then _ else _) = _
        by_cases h : Pos w
        · rw [ite_eq_left h]; exact Quot.sound (oriented_symm h)
        · rw [ite_eq_right h]
          exact Quot.sound (oriented_symm ((oriented_or hd (iso (W1 (cls w)).symm)).resolve_left h))
      right_inv := by
        rintro (c | c)
        · exact FW c
        · show F (mirror (W c)) = _
          rw [Fm, FW]; rfl
      continuous_toFun := continuous_quot_lift _ Fc
      continuous_invFun := Continuous.sumElim (continuous_quot_mk.comp Wc) (continuous_quot_mk.comp (mc.comp Wc)) }
  refine ⟨H, fun w => ?_, fun w w' h => ?_⟩
  · show F w = _ ∨ F w = _
    by_cases h : Pos w
    · exact Or.inl (ite_eq_left h)
    · exact Or.inr (ite_eq_right h)
  · have : w' = mirror w := Subtype.ext (funext h)
    rw [this]; exact Fm w

end NamelessShapes.PrintedSentences
