/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.RemarkTetrahedral
public import NamelessShapes.ExampleInterval

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
1. The action. For an automorphism s and a realization w let (s w)_(s(a)) = w_a. This is a realization, it depends continuously on w, and (s t) w = s (t w). If a linear bijection takes w to w' up to positive factors, then it takes s w to s w' with the same factors in the changed order. So s acts on the classes, and this action is continuous
   because the space of the classes has the quotient topology. The inverse is the action of the inverse of s.
2. Forms of a facet. The vectors of the vertices of a facet span a space of codimension 1. Two forms that are 0 on it are proportional, f' = c f, because f is not 0. At a vertex outside the facet both are positive, so c > 0.
3. T_2. Take the point t of the first leg to t and the point t of the second leg to -t. The inverse is t = x for x >= 0 and t = -x for x <= 0; both agree at 0, so it is continuous.
4. T_3. Take the point t of the leg k to t times the tip k, with the tips (0,-1), (1,1), (-1,1). The inverse takes x to the point |x_2| of the leg 0, 1 or 2, if x_2 <= 0, if x_1 >= 0, or else. These cases are closed sets of the letter, and two of them meet only in 0.

=== FIDELITY
Printed (Section 2.1): "It acts on Real(P) by (alpha w)_(alpha(a))=w_a, and this induces an action on M(P) by homeomorphisms." Lean: `aut_acts_by_homeomorphisms`, with the homeomorphisms on Real(P) too.
Printed (Section 2.1): "A form of a facet of a polytope is a form that is non-negative on the polytope and 0 exactly on this facet; it is unique up to a positive factor."
Lean: `facet_form_unique`. A form is an affine function b + sum a_k x_k. Non-negative and 0 exactly on the facet are said of the vertices; this is the same, because the polytope is their convex hull.
Printed (Section 7): "So T_1=[0,1), T_2 is an open interval, and T_3 is an open letter Y."
Lean: `stars` and `star_two`. The open interval is (0,1), and (-1,1) in `star_two`. The letter Y is the union of three half-open segments in the plane from 0 to (0,-1), (1,1) and (-1,1), without these ends.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `aut_acts_by_homeomorphisms` STRONGER: homeomorphisms on Real(P) too, and v is not assumed to be a polytope. `facet_form_unique` SAME. `stars` SAME. `star_two` SAME.
-/

namespace NamelessShapes.Remarks

open NamelessShapes.Challenge NamelessShapes.Solution Set Topology

/-! ## The action of `Aut(P)` -/
section
variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ}

/-- The realization `σ w` with `(σ w)_{σ a} = w_a`. -/
noncomputable def rename (σ : Aut v) (w : Realization v) : Realization v := (exists_renamed σ w).choose

theorem rename_spec (σ : Aut v) (w : Realization v) : IsRenamed (σ : Equiv.Perm V) w (rename σ w) := (exists_renamed σ w).choose_spec.1

theorem rename_apply (σ : Aut v) (w : Realization v) (a : V) : (rename σ w).1 a = w.1 ((σ : Equiv.Perm V).symm a) := by
  have h := rename_spec σ w ((σ : Equiv.Perm V).symm a)
  rwa [Equiv.apply_symm_apply] at h

theorem rename_continuous (σ : Aut v) : Continuous (rename σ) :=
  Continuous.subtype_mk (f := fun w : Realization v => (rename σ w).1) (continuous_pi fun a => by
    simp only [rename_apply]; exact (continuous_apply _).comp continuous_subtype_val) _

theorem rename_one (w : Realization v) : rename 1 w = w := Subtype.ext (funext fun a => rename_apply 1 w a)

theorem rename_mul (σ τ : Aut v) (w : Realization v) : rename (σ * τ) w = rename σ (rename τ w) :=
  Subtype.ext (funext fun a => by rw [rename_apply, rename_apply, rename_apply]; rfl)

theorem rename_cls (σ : Aut v) {w w' : Realization v} (h : IsProjIso w.1 w'.1 (Equiv.refl V)) : IsProjIso (rename σ w).1 (rename σ w').1 (Equiv.refl V) := by
  obtain ⟨g, k, hk⟩ := h
  refine ⟨g, fun a => k ((σ : Equiv.Perm V).symm a), fun a => ?_⟩
  simp only [rename_apply, Equiv.refl_apply]
  exact hk _

/-- The action on the realizations. -/
@[instance_reducible] noncomputable def renameAction : MulAction (Aut v) (Realization v) where
  smul := rename
  one_smul := rename_one
  mul_smul := rename_mul

/-- The action on the classes with names. -/
@[instance_reducible] noncomputable def classAction : MulAction (Aut v) (ShapeSpace v) where
  smul σ := Quot.map (rename σ) fun _ _ h => rename_cls σ h
  one_smul := by rintro ⟨w⟩; exact congrArg cls (rename_one w)
  mul_smul σ τ := by rintro ⟨w⟩; exact congrArg cls (rename_mul σ τ w)

/-- **Section 2.1.** `Aut(P)` acts on `Real(P)` by `(σ w)_{σ a} = w_a`, and this induces an action on `𝓜(P)`. Each `σ` acts on both spaces by a homeomorphism. -/
theorem aut_acts_by_homeomorphisms (v : V → Fin d → ℝ) : ∃ (_ : MulAction (Aut v) (Realization v)) (_ : MulAction (Aut v) (ShapeSpace v)),
    (∀ (σ : Aut v) (w : Realization v), IsRenamed (σ : Equiv.Perm V) w (σ • w)) ∧ (∀ (σ : Aut v) (w : Realization v), σ • cls w = cls (σ • w)) ∧
      (∀ σ : Aut v, IsHomeomorph fun w : Realization v => σ • w) ∧ ∀ σ : Aut v, IsHomeomorph fun c : ShapeSpace v => σ • c := by
  let i1 : MulAction (Aut v) (Realization v) := renameAction
  let i2 : MulAction (Aut v) (ShapeSpace v) := classAction
  have c1 : ∀ σ : Aut v, Continuous fun w : Realization v => σ • w := rename_continuous
  have c2 : ∀ σ : Aut v, Continuous fun c : ShapeSpace v => σ • c := fun σ => continuous_quot_lift _ (continuous_quot_mk.comp (rename_continuous σ))
  refine ⟨i1, i2, rename_spec, fun _ _ => rfl, fun σ => ?_, fun σ => ?_⟩
  · exact (Homeomorph.mk (MulAction.toPerm σ) (c1 σ) (c1 σ⁻¹)).isHomeomorph
  · exact (Homeomorph.mk (MulAction.toPerm σ) (c2 σ) (c2 σ⁻¹)).isHomeomorph

/-- **Section 2.1.** A form of a facet is unique up to a positive factor. An affine function `b + ∑ a_k x_k` that is non-negative at the vertices and `0` exactly at the vertices of the facet `Z` is
a positive multiple of each other one. -/
theorem facet_form_unique [Finite V] (hv : IsPolytope v) {Z : Set V} (hZ : IsFacet v Z) {b b' : ℝ} {a a' : Fin d → ℝ} (h : ∀ i, 0 ≤ b + ∑ k, a k * v i k) (hz : Z = {i | b + ∑ k, a k * v i k = 0})
    (h' : ∀ i, 0 ≤ b' + ∑ k, a' k * v i k) (hz' : Z = {i | b' + ∑ k, a' k * v i k = 0}) : ∃ c : ℝ, 0 < c ∧ b' = c * b ∧ ∀ k, a' k = c * a k := by
  classical
  let L : ℝ → (Fin d → ℝ) → Module.Dual ℝ (ℝ × (Fin d → ℝ)) := fun b a => b • LinearMap.fst ℝ ℝ (Fin d → ℝ) + (∑ k, a k • (LinearMap.proj k : (Fin d → ℝ) →ₗ[ℝ] ℝ)) ∘ₗ LinearMap.snd ℝ ℝ (Fin d → ℝ)
  have val : ∀ b a t x, L b a (t, x) = b * t + ∑ k, a k * x k := fun b a t x => by simp [L]
  obtain ⟨i0, hi0⟩ : ∃ i, i ∉ Z := by by_contra q; push Not at q; exact hZ.2.1 (Set.eq_univ_of_forall q)
  have p0 : 0 < b + ∑ k, a k * v i0 k := lt_of_le_of_ne (h i0) fun q => hi0 (by rw [hz]; exact q.symm)
  have p0' : 0 < b' + ∑ k, a' k * v i0 k := lt_of_le_of_ne (h' i0) fun q => hi0 (by rw [hz']; exact q.symm)
  let w : PT4.G.Real v := ⟨v, hv, fun Z => by simp⟩
  have ne : L b a ≠ 0 := fun q => by
    have := val b a 1 (v i0); rw [q, mul_one] at this; exact p0.ne this
  obtain ⟨c, hc⟩ := PT4.MirC.form_prop w ⟨Z, hZ⟩ ne (g := L b' a') (fun i hi => by
    show L b a (1, v i) = 0; rw [val, mul_one]; have hi : i ∈ Z := hi; rw [hz] at hi; exact hi) (fun i hi => by
    show L b' a' (1, v i) = 0; rw [val, mul_one]; have hi : i ∈ Z := hi; rw [hz'] at hi; exact hi)
  have ev : ∀ (t : ℝ) (x : Fin d → ℝ), b' * t + ∑ k, a' k * x k = c * (b * t + ∑ k, a k * x k) := fun t x => by
    rw [← val, ← val, hc]; rfl
  refine ⟨c, ?_, ?_, fun k => ?_⟩
  · have := ev 1 (v i0); rw [mul_one, mul_one] at this
    rw [this] at p0'; exact (pos_iff_pos_of_mul_pos p0').2 p0
  · simpa using ev 1 0
  · simpa [Pi.single_apply] using ev 0 (Pi.single k 1)
end

/-! ## The stars with one, two and three legs -/

/-- The point with the parameter `t` on the leg `k`. -/
def onLeg {m : ℕ} (k : Fin m) (t : Ico (0 : ℝ) 1) : Star m := Quot.mk _ (k, t)

theorem onLeg_continuous {m : ℕ} (k : Fin m) : Continuous (onLeg k) := continuous_quot_mk.comp (Continuous.prodMk_right _)

/-- the number `x`, cut off at `0` -/
noncomputable def cut (x : ℝ) (h : x < 1) : Ico (0 : ℝ) 1 := ⟨max x 0, le_max_right _ _, max_lt h one_pos⟩

/-- **Section 7.** `T_2` is an open interval: a homeomorphism takes the point `t` of the first leg to `t` and the point `t` of the second leg to `-t`. -/
theorem star_two : ∃ H : Star 2 ≃ₜ Ioo (-1 : ℝ) 1, (∀ t, (H (onLeg 0 t) : ℝ) = t) ∧ ∀ t, (H (onLeg 1 t) : ℝ) = -t := by
  let f : Fin 2 → Ico (0 : ℝ) 1 → Ioo (-1 : ℝ) 1 := ![fun t => ⟨t, by linarith [t.2.1], t.2.2⟩, fun t => ⟨-t, by linarith [t.2.2], by linarith [t.2.1]⟩]
  have f0 : ∀ i (t : Ico (0 : ℝ) 1), (t : ℝ) = 0 → ((f i t : Ioo (-1 : ℝ) 1) : ℝ) = 0 := fun i t h => by fin_cases i <;> simp [f, h]
  let F : Star 2 → Ioo (-1 : ℝ) 1 := Quot.lift (fun p => f p.1 p.2) (by
    rintro ⟨i, x⟩ ⟨j, y⟩ (h | ⟨h, h'⟩)
    · rw [h]
    · exact Subtype.ext ((f0 i x h).trans (f0 j y h').symm))
  let B : Ioo (-1 : ℝ) 1 → Star 2 := fun x => if 0 ≤ (x : ℝ) then onLeg 0 (cut x x.2.2) else onLeg 1 (cut (-x) (by linarith [x.2.1]))
  have cF : Continuous F := continuous_quot_lift _ (continuous_prod_of_discrete_left.2 fun i => by
    fin_cases i
    · exact Continuous.subtype_mk continuous_subtype_val _
    · exact Continuous.subtype_mk continuous_subtype_val.neg _)
  have cB : Continuous B := by
    refine Continuous.if_le ((onLeg_continuous 0).comp ?_) ((onLeg_continuous 1).comp ?_) continuous_const continuous_subtype_val fun x hx => ?_
    · exact Continuous.subtype_mk (continuous_subtype_val.max continuous_const) _
    · exact Continuous.subtype_mk (continuous_subtype_val.neg.max continuous_const) _
    · refine Quot.sound (Or.inr ⟨?_, ?_⟩)
      · show max (x : ℝ) 0 = 0
        rw [← hx, max_self]
      · show max (-(x : ℝ)) 0 = 0
        rw [← hx, neg_zero, max_self]
  refine ⟨{ toFun := F, invFun := B, left_inv := ?_, right_inv := ?_, continuous_toFun := cF, continuous_invFun := cB }, fun t => rfl, fun t => rfl⟩
  · rintro ⟨i, t⟩
    fin_cases i
    · show B ⟨t, _⟩ = onLeg 0 t
      show (if 0 ≤ (t : ℝ) then onLeg 0 _ else _) = _
      rw [ite_eq_left t.2.1]
      exact congrArg (onLeg 0) (Subtype.ext (max_eq_left t.2.1))
    · show B ⟨-t, _⟩ = onLeg 1 t
      show (if 0 ≤ (-t : ℝ) then onLeg 0 _ else onLeg 1 _) = _
      split_ifs with h
      · have h0 : (t : ℝ) = 0 := le_antisymm (by linarith) t.2.1
        refine Quot.sound (Or.inr ⟨?_, h0⟩)
        show max (-(t : ℝ)) 0 = 0
        rw [h0, neg_zero, max_self]
      · refine congrArg (onLeg 1) (Subtype.ext ?_)
        show max (- -(t : ℝ)) 0 = t
        rw [neg_neg]; exact max_eq_left t.2.1
  · intro x
    show F (if 0 ≤ (x : ℝ) then _ else _) = x
    split_ifs with h
    · exact Subtype.ext (max_eq_left h)
    · refine Subtype.ext ?_
      show -(max (-(x : ℝ)) 0) = x
      rw [max_eq_left (by linarith), neg_neg]

/-- The ends of the letter `Y`: `(0, -1)`, `(1, 1)` and `(-1, 1)`. -/
def tip : Fin 3 → ℝ × ℝ := ![(0, -1), (1, 1), (-1, 1)]

/-- An open letter `Y` in the plane: the segments from `0` to the three tips, without the tips. -/
def letterY : Set (ℝ × ℝ) := {p | ∃ (k : Fin 3) (t : Ico (0 : ℝ) 1), p = (t : ℝ) • tip k}

/-- **Section 7.** `T_1 = [0, 1)`, `T_2` is an open interval, and `T_3` is an open letter `Y`: the point `t` of the leg `k` goes to `t` times the tip `k`. -/
theorem stars : Nonempty (Star 1 ≃ₜ Ico (0 : ℝ) 1) ∧ Nonempty (Star 2 ≃ₜ Ioo (0 : ℝ) 1) ∧ ∃ H : Star 3 ≃ₜ letterY, ∀ k t, (H (onLeg k t) : ℝ × ℝ) = (t : ℝ) • tip k := by
  refine ⟨NamelessShapes.Examples.star_one, ⟨star_two.choose.trans ?_⟩, ?_⟩
  · exact {
      toFun := fun x => ⟨((x : ℝ) + 1) / 2, by linarith [x.2.1], by linarith [x.2.2]⟩
      invFun := fun x => ⟨2 * (x : ℝ) - 1, by linarith [x.2.1], by linarith [x.2.2]⟩
      left_inv := fun x => Subtype.ext (by show 2 * (((x : ℝ) + 1) / 2) - 1 = x; ring)
      right_inv := fun x => Subtype.ext (by show (2 * (x : ℝ) - 1 + 1) / 2 = x; ring)
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      continuous_invFun := Continuous.subtype_mk (by fun_prop) _ }
  let f : Fin 3 → Ico (0 : ℝ) 1 → letterY := fun k t => ⟨(t : ℝ) • tip k, k, t, rfl⟩
  let F : Star 3 → letterY := Quot.lift (fun p => f p.1 p.2) (by
    rintro ⟨i, x⟩ ⟨j, y⟩ (h | ⟨h, h'⟩)
    · rw [h]
    · refine Subtype.ext ?_
      show (x : ℝ) • tip i = (y : ℝ) • tip j
      have h : (x : ℝ) = 0 := h
      have h' : (y : ℝ) = 0 := h'
      rw [h, h', zero_smul, zero_smul])
  have cF : Continuous F := continuous_quot_lift _ (continuous_prod_of_discrete_left.2 fun i => Continuous.subtype_mk (continuous_subtype_val.smul continuous_const) _)
  have b1 : ∀ p : letterY, |p.1.2| < 1 := by
    rintro ⟨_, k, t, rfl⟩
    have h1 := t.2.1; have h2 := t.2.2
    rw [abs_lt]
    fin_cases k <;> simp [tip] <;> constructor <;> linarith
  let c : letterY → Ico (0 : ℝ) 1 := fun p => ⟨|p.1.2|, abs_nonneg _, b1 p⟩
  have cc : Continuous c := Continuous.subtype_mk (continuous_subtype_val.snd.abs) _
  let B : letterY → Star 3 := fun p => if p.1.2 ≤ 0 then onLeg 0 (c p) else if 0 ≤ p.1.1 then onLeg 1 (c p) else onLeg 2 (c p)
  have B0 : ∀ k t, B (f k t) = onLeg k t := fun k t => by
    have h1 := t.2.1
    have zz : (t : ℝ) = 0 → ∀ (i j : Fin 3) (s : Ico (0 : ℝ) 1), (s : ℝ) = 0 → onLeg i s = onLeg j t := fun h i j s hs => Quot.sound (Or.inr ⟨hs, h⟩)
    fin_cases k
    · show (if (t : ℝ) * (-1) ≤ 0 then onLeg 0 (c _) else _) = onLeg 0 t
      rw [ite_eq_left (by linarith)]
      refine congrArg (onLeg 0) (Subtype.ext ?_)
      show |(t : ℝ) * (-1)| = t
      rw [abs_mul, abs_neg, abs_one, mul_one, abs_of_nonneg h1]
    · show (if (t : ℝ) * 1 ≤ 0 then onLeg 0 (c _) else if 0 ≤ (t : ℝ) * 1 then onLeg 1 (c _) else _) = onLeg 1 t
      have e : ((c (f 1 t) : Ico (0 : ℝ) 1) : ℝ) = t := by show |(t : ℝ) * 1| = t; rw [mul_one, abs_of_nonneg h1]
      split_ifs with q q'
      · have h : (t : ℝ) = 0 := by linarith
        exact zz h 0 1 _ (e.trans h)
      · exact congrArg (onLeg 1) (Subtype.ext e)
      · exact absurd (by linarith) q'
    · show (if (t : ℝ) * 1 ≤ 0 then onLeg 0 (c _) else if 0 ≤ (t : ℝ) * (-1) then onLeg 1 (c _) else onLeg 2 (c _)) = onLeg 2 t
      have e : ((c (f 2 t) : Ico (0 : ℝ) 1) : ℝ) = t := by show |(t : ℝ) * 1| = t; rw [mul_one, abs_of_nonneg h1]
      split_ifs with q q'
      · have h : (t : ℝ) = 0 := by linarith
        exact zz h 0 2 _ (e.trans h)
      · have h : (t : ℝ) = 0 := by linarith
        exact zz h 1 2 _ (e.trans h)
      · exact congrArg (onLeg 2) (Subtype.ext e)
  have on : ∀ p : letterY, p.1.1 = 0 → 0 ≤ p.1.2 → p.1.2 = 0 := by
    rintro ⟨_, k, t, rfl⟩ h1 h2
    have h := t.2.1
    have h1 : (t : ℝ) * (tip k).1 = 0 := h1
    have h2 : 0 ≤ (t : ℝ) * (tip k).2 := h2
    show (t : ℝ) * (tip k).2 = 0
    fin_cases k
    · have h2 : 0 ≤ (t : ℝ) * (-1) := h2
      show (t : ℝ) * (-1) = 0; linarith
    · exact h1
    · have h1 : (t : ℝ) * (-1) = 0 := h1
      show (t : ℝ) * 1 = 0; linarith
  have cB : Continuous B := by
    -- the plane is cut along the two closed half planes, and the upper one along the vertical line
    have cen : ∀ (i j : Fin 3) (p : letterY), p.1.2 = 0 → onLeg i (c p) = onLeg j (c p) := fun i j p h => Quot.sound (Or.inr ⟨by show |p.1.2| = 0; rw [h, abs_zero], by show |p.1.2| = 0; rw [h, abs_zero]⟩)
    let u : letterY → Star 3 := fun p => if p.1.2 ≤ 0 then onLeg 0 (c p) else onLeg 1 (c p)
    let u' : letterY → Star 3 := fun p => if p.1.2 ≤ 0 then onLeg 0 (c p) else onLeg 2 (c p)
    have cu : Continuous u := Continuous.if_le ((onLeg_continuous 0).comp cc) ((onLeg_continuous 1).comp cc) continuous_subtype_val.snd continuous_const fun p h => cen 0 1 p h
    have cu' : Continuous u' := Continuous.if_le ((onLeg_continuous 0).comp cc) ((onLeg_continuous 2).comp cc) continuous_subtype_val.snd continuous_const fun p h => cen 0 2 p h
    have e : B = fun p : letterY => if 0 ≤ p.1.1 then u p else u' p := funext fun p => by
      show (if p.1.2 ≤ 0 then _ else if 0 ≤ p.1.1 then _ else _) = if 0 ≤ p.1.1 then (if p.1.2 ≤ 0 then _ else _) else (if p.1.2 ≤ 0 then _ else _)
      split_ifs <;> rfl
    rw [e]
    refine Continuous.if_le cu cu' continuous_const continuous_subtype_val.fst fun p h => ?_
    show (if p.1.2 ≤ 0 then _ else _) = if p.1.2 ≤ 0 then _ else _
    split_ifs with q
    · rfl
    · exact absurd (on p h.symm (not_le.1 q).le).le q
  refine ⟨{ toFun := F, invFun := B, left_inv := ?_, right_inv := ?_, continuous_toFun := cF, continuous_invFun := cB }, fun k t => rfl⟩
  · rintro ⟨k, t⟩; exact B0 k t
  · rintro ⟨_, k, t, rfl⟩
    show F (B (f k t)) = f k t
    rw [B0]; rfl

end NamelessShapes.Remarks
