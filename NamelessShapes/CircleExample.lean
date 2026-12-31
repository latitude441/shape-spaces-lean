/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.ExampleInterval
public import NamelessShapes.ShortProofs.WeakSystems

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Example 7.1, second paragraph, and Figure 15: the closed interval and the two actions on the circle

=== HAND PROOF
Printed: The closed interval occurs in the same way (Figure 15). Write [-1,1] as {x : 1 - x² ≥ 0}. The space with names is the circle x² + z² = 1, and both end points are classes of symmetric polytopes. The group with two elements can also act on the circle by (x,z) ↦ (-x,-z). By Theorem C this action occurs too. Then the space without names is again a circle, and no realization has a projective symmetry that moves a vertex.

1. `two_elements`. Let f be an involution of a basic set S that is given by polynomials with rational coefficients. The group {1,-1} acts on S by f. The matrix ρ = diag(-1,-1,1,1) is not a reflection. So Theorem D without marked faces gives a 4-polytope P with more than N vertices, whose automorphisms are 1 and one other, σ, and with M(P) homeomorphic to S, where σ acts by f; ρ takes the vertex a of W(y) to the vertex σ(a) of W(f(y)).
2. `symmetry_iff_fixed`. A projective map takes the vertex a of w to the vertex σ(a) for all a if and only if σ fixes the class of w: if w' is w with the names changed by σ, then w'_{σ(a)} = w_a, so the first statement says that w' and w are equivalent with their names. The class of w' is f of the class of w. So σ comes from a projective symmetry of w exactly if f fixes the point of w.
3. The interval. Let S be the circle and f(x,z) = (x,-z). Two points of the circle with the same x have the same z², so they are in one orbit; and x ↦ (x, √(1-x²)) is continuous. So the quotient is [-1,1], by (x,z) ↦ x. The fixed points are those with z = 0, that is (1,0) and (-1,0). At these two points f(y) = y, so ρ is a symmetry of W(y).
4. The antipodal action. Let f(x,z) = (-x,-z). It has no fixed point on the circle, so by 2 no projective map induces σ on a realization. A projective symmetry of w permutes the names by an automorphism of P, that is by 1 or by σ, so it moves no vertex. The map (x,z) ↦ (x²-z², 2xz) of the circle to itself, the square of the complex number x+iz, is onto and continuous, and two points have the same image exactly if they are equal or antipodal. The circle is compact and the quotient of the circle is compact, so the induced bijection of the quotient to the circle is a homeomorphism.

=== STATEMENTS
* `closed_interval` : the first three sentences and the caption of Figure 15.
* `antipodal_circle` : the last three sentences.

=== FIDELITY
A point y of the circle has the coordinates x = y 0 and z = y 1. "Symmetric polytope": the matrix diag(-1,-1,1,1) takes the vertex a of the realization W(y) to its vertex σ(a), and σ ≠ 1. "It exchanges the two halves of the circle" is the clause `action`: σ acts by (x,z) ↦ (x,-z). "It fixes two classes" is the clause `fixed`: the classes that σ fixes are those over (1,0) and (-1,0); the clause `symmetries` says more, namely that these are also the classes whose realizations have a projective symmetry other than the identity.
The antipodal action is stated in each dimension d ≥ 4; the print does not name the dimension there. "No realization has a projective symmetry that moves a vertex": if a linear bijection of ℝ × ℝ^d takes the vectors (1, w_a) to positive multiples of the vectors (1, w_{τ(a)}) for a permutation τ of the names, then τ = 1.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `closed_interval` SAME as the first three sentences and the caption of Figure 15. That ρ takes W(x,z) to W(x,-z) is stated at the two end points only; the text says "in the same way" there.
* `antipodal_circle` STRONGER than the last three sentences: each dimension d ≥ 4, more than N vertices, and the map that forgets the names is explicit.
-/

open Set Topology

namespace NamelessShapes.Examples

open NamelessShapes.Challenge NamelessShapes.Solution

section symmetry

variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ}

/-- `σ` is induced by a projective symmetry of `w` if and only if to change the names by `σ` does not change the class of `w`. -/
theorem symmetry_iff_fixed {σ : Equiv.Perm V} {w w' : Realization v} (h : IsRenamed σ w w') : IsProjIso w.1 w.1 σ ↔ cls w' = cls w := by
  have eq : cls w = cls w' ↔ IsProjIso w.1 w'.1 (Equiv.refl V) := ⟨fun e => ((names_equivalence v).eqvGen_iff).1 (Quot.eqvGen_exact e), fun e => Quot.sound e⟩
  have eq' : cls w' = cls w ↔ IsProjIso w'.1 w.1 (Equiv.refl V) := ⟨fun e => ((names_equivalence v).eqvGen_iff).1 (Quot.eqvGen_exact e), fun e => Quot.sound e⟩
  rw [eq']
  constructor
  · rintro ⟨g, k, hk⟩
    refine ⟨g, fun a => k (σ.symm a), fun a => ⟨(hk _).1, ?_⟩⟩
    have h1 := (hk (σ.symm a)).2
    have h2 := h (σ.symm a)
    rw [Equiv.apply_symm_apply] at h1 h2
    rw [h2]; exact h1
  · rintro ⟨g, k, hk⟩
    refine ⟨g, fun a => k (σ a), fun a => ⟨(hk _).1, ?_⟩⟩
    have h1 := (hk (σ a)).2
    rw [h a] at h1
    exact h1

/-- A projective symmetry of a realization permutes the names by an automorphism. -/
theorem symmetry_mem_aut {σ : Equiv.Perm V} (w : Realization v) (h : IsProjIso w.1 w.1 σ) : σ ∈ Aut v := PT4.Cor.aut_of_proj h

end symmetry

/-- An involution of `S` as an action of `{1, -1}`. -/
@[reducible] def involution {S : Type} (f : S → S) (hf : ∀ y, f (f y) = y) : MulAction ℤˣ S where
  smul g y := if g = 1 then y else f y
  one_smul y := ite_eq_left rfl
  mul_smul g h y := by
    show (if g * h = 1 then y else f y) = if g = 1 then (if h = 1 then y else f y) else f (if h = 1 then y else f y)
    rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl <;> simp [hf]

/-- The unit circle `x² + z² = 1`; the point `y` has the coordinates `x = y 0` and `z = y 1`. -/
def circle : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 = 1}

theorem circle_basic : IsBasic circle :=
  ⟨{MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1}, ∅, by ext y; simp [circle, sub_eq_zero]⟩

theorem circle_ext {y y' : circle} (h0 : y.1 0 = y'.1 0) (h1 : y.1 1 = y'.1 1) : y = y' :=
  Subtype.ext (funext fun i => by fin_cases i <;> assumption)

theorem circle_eq (y : circle) : y.1 0 ^ 2 + y.1 1 ^ 2 = 1 := y.2

/-- `(x, z) ↦ (x, -z)` -/
def upsideDown (y : circle) : circle := ⟨![y.1 0, -y.1 1], by have := circle_eq y; show y.1 0 ^ 2 + (-y.1 1) ^ 2 = 1; rw [neg_sq]; exact this⟩

/-- `(x, z) ↦ (-x, -z)` -/
def antipode (y : circle) : circle := ⟨![-y.1 0, -y.1 1], by have := circle_eq y; show (-y.1 0) ^ 2 + (-y.1 1) ^ 2 = 1; rw [neg_sq, neg_sq]; exact this⟩

/-- the points `(1, 0)` and `(-1, 0)` -/
def endPoint (u : ℤˣ) : circle := ⟨![((u : ℤ) : ℝ), 0], by show ((u : ℤ) : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1; rcases Int.units_eq_one_or u with rfl | rfl <;> simp⟩

theorem upsideDown_two (y : circle) : upsideDown (upsideDown y) = y := circle_ext rfl (neg_neg _)
theorem antipode_two (y : circle) : antipode (antipode y) = y := circle_ext (neg_neg _) (neg_neg _)

theorem upsideDown_fixed (y : circle) : upsideDown y = y ↔ y = endPoint 1 ∨ y = endPoint (-1) := by
  constructor
  · intro h
    have h1 : -y.1 1 = y.1 1 := congrArg (fun q : circle => q.1 1) h
    have h0 : y.1 1 = 0 := by linarith
    have h2 := circle_eq y
    rw [h0] at h2
    have h3 : (y.1 0 - 1) * (y.1 0 + 1) = 0 := by linarith
    rcases (mul_eq_zero.1 h3).imp (fun h : y.1 0 - 1 = 0 => (by linarith : y.1 0 = 1)) (fun h : y.1 0 + 1 = 0 => (by linarith : y.1 0 = -1)) with h4 | h4
    · left; refine circle_ext ?_ h0; rw [h4]; show (1 : ℝ) = (((1 : ℤˣ) : ℤ) : ℝ); simp
    · right; refine circle_ext ?_ h0; rw [h4]; show (-1 : ℝ) = (((-1 : ℤˣ) : ℤ) : ℝ); simp
  · rintro (rfl | rfl) <;> exact circle_ext rfl neg_zero

theorem antipode_ne (y : circle) : antipode y ≠ y := fun h => by
  have h0 : -y.1 0 = y.1 0 := congrArg (fun q : circle => q.1 0) h
  have h1 : -y.1 1 = y.1 1 := congrArg (fun q : circle => q.1 1) h
  have h2 := circle_eq y
  have a0 : y.1 0 = 0 := by linarith
  have a1 : y.1 1 = 0 := by linarith
  rw [a0, a1] at h2; norm_num at h2

/-- an involution with polynomial coordinates acts by basic maps -/
theorem involution_basic {f : circle → circle} {hf : ∀ y, f (f y) = y} (p : Fin 2 → MvPolynomial (Fin 2) ℚ) (hp : ∀ (y : circle) j, (f y).1 j = MvPolynomial.aeval y.1 (p j)) :
    let _ := involution f hf; ActsByBasicMaps ℤˣ circle := by
  intro _ g
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact PT4.Cor.poly_basic circle_basic (fun j => MvPolynomial.X j) fun y j => by rw [one_smul]; simp
  · exact PT4.Cor.poly_basic circle_basic p hp

/-- The group with two elements over the circle, in dimension `d`: `R` is a matrix of order two that is not a reflection. -/
theorem two_elements {d : ℕ} (hd : 4 ≤ d) (R : ℤˣ →* O d) (hR : Function.Injective R) (nr : ∀ u, ¬ IsReflection (R u)) (f : circle → circle) (hf : ∀ y, f (f y) = y)
    (p : Fin 2 → MvPolynomial (Fin 2) ℚ) (hp : ∀ (y : circle) j, (f y).1 j = MvPolynomial.aeval y.1 (p j)) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (σ : Equiv.Perm V) (Θ : ShapeSpace v ≃ₜ circle) (Θ₀ : ShapeSpace₀ v ≃ₜ Quot fun y y' : circle => y' = y ∨ y' = f y) (W : circle → Realization v),
      N < Fintype.card V ∧ IsPolytope v ∧ σ ≠ 1 ∧ (∀ τ : Equiv.Perm V, IsCombIso v v τ ↔ τ = 1 ∨ τ = σ) ∧ Continuous W ∧ (∀ y, Θ (cls (W y)) = y) ∧
      (∀ w w' : Realization v, IsRenamed σ w w' → Θ (cls w') = f (Θ (cls w))) ∧ (∀ w : Realization v, Θ₀ (cls₀ w) = Quot.mk _ (Θ (cls w))) ∧
      (∀ y a, R (-1) (point ((W y).1 a)) = point ((W (f y)).1 (σ a))) ∧ ∀ w : Realization v, IsProjIso w.1 w.1 σ ↔ f (Θ (cls w)) = Θ (cls w) := by
  let _ := involution f hf
  let _ : MulAction ℤˣ Empty := { smul := fun _ j => j, one_smul := fun j => j.elim, mul_smul := fun _ _ j => j.elim }
  have ne : circle.Nonempty := ⟨_, (endPoint 1).2⟩
  obtain ⟨V, fV, v, s, Θ, W, -, h1, h2, h3, -⟩ := theorem_D d hd ℤˣ R hR (Fin 2) circle circle_basic ne (involution_basic p hp)
    (fun _ g hg => (nr g hg).elim) Empty (fun _ j => j.elim) (fun _ => Empty) (fun _ => 0) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
    (fun j => j.elim) (fun j => j.elim) (fun _ j => j.elim) (fun _ j => j.elim) (fun _ j => j.elim) (fun _ j => j.elim) N
  obtain ⟨T, hT⟩ := PT4.Cor.names_forgotten (G := ℤˣ) s Θ h3.equivariant
  have neg : ∀ y : circle, (-1 : ℤˣ) • y = f y := fun y => ite_eq_right (by decide)
  have rel : ∀ y y' : circle, (∃ g : ℤˣ, g • y = y') ↔ y' = y ∨ y' = f y := fun y y' => by
    constructor
    · rintro ⟨g, rfl⟩
      rcases Int.units_eq_one_or g with rfl | rfl
      exacts [Or.inl (one_smul _ _), Or.inr (neg y)]
    · rintro (rfl | rfl)
      exacts [⟨1, one_smul _ _⟩, ⟨-1, neg y⟩]
  have act : ∀ w w' : Realization v, IsRenamed (s (-1) : Equiv.Perm V) w w' → Θ (cls w') = f (Θ (cls w)) := fun w w' h => (h3.equivariant (-1) w w' h).trans (neg _)
  refine ⟨V, fV, v, (s (-1) : Equiv.Perm V), Θ, T.trans (Homeomorph.Quot.congr (Homeomorph.refl circle) rel), W, h1, h2, ?_, fun τ => ?_, h3.continuous,
    fun y => by rw [h3.inClass, Θ.apply_symm_apply], act, fun w => ?_, fun y a => ?_, fun w => ?_⟩
  · intro h
    have : s (-1) = s 1 := by rw [map_one]; exact Subtype.ext h
    exact absurd (s.injective this) (by decide)
  · constructor
    · intro h
      obtain ⟨g, hg⟩ := s.surjective ⟨τ, h⟩
      have e : τ = (s g : Equiv.Perm V) := by rw [hg]
      rcases Int.units_eq_one_or g with rfl | rfl
      · left; rw [e, map_one]; rfl
      · right; exact e
    · rintro (rfl | rfl)
      exacts [(Aut v).one_mem, (s (-1)).2]
  · exact congrArg (Homeomorph.Quot.congr (Homeomorph.refl circle) rel) (hT w)
  · have := h3.isometry (-1) y a
    rwa [neg] at this
  · obtain ⟨w', hw', -⟩ := exists_renamed (s (-1)) w
    rw [symmetry_iff_fixed hw', ← act w w' hw', Θ.injective.eq_iff]

/-- The circle modulo `(x, z) ↦ (x, -z)` is `[-1, 1]`, by `(x, z) ↦ x`. -/
theorem halves : ∃ H : (Quot fun y y' : circle => y' = y ∨ y' = upsideDown y) ≃ₜ Icc (-1 : ℝ) 1, ∀ y : circle, (H (Quot.mk _ y) : ℝ) = y.1 0 := by
  have bd : ∀ y : circle, y.1 0 ∈ Icc (-1 : ℝ) 1 := fun y => by
    have := circle_eq y
    exact abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (y.1 1)]))
  let f : circle → Icc (-1 : ℝ) 1 := fun y => ⟨y.1 0, bd y⟩
  have hf : Continuous f := Continuous.subtype_mk ((continuous_apply 0).comp continuous_subtype_val) _
  have inv : ∀ y y' : circle, (y' = y ∨ y' = upsideDown y) → f y = f y' := by rintro y y' (rfl | rfl) <;> rfl
  have pos : ∀ x : Icc (-1 : ℝ) 1, 0 ≤ 1 - x.1 ^ 2 := fun x => by nlinarith [x.2.1, x.2.2]
  let r : Icc (-1 : ℝ) 1 → circle := fun x => ⟨![x.1, √(1 - x.1 ^ 2)], by show x.1 ^ 2 + √(1 - x.1 ^ 2) ^ 2 = 1; rw [Real.sq_sqrt (pos x)]; ring⟩
  have hr : Continuous r := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact continuous_subtype_val
    · show Continuous fun x : Icc (-1 : ℝ) 1 => √(1 - x.1 ^ 2)
      fun_prop
  refine ⟨{ toFun := Quot.lift f inv, invFun := fun x => Quot.mk _ (r x), left_inv := ?_, right_inv := fun x => rfl
            continuous_toFun := continuous_quot_lift _ hf, continuous_invFun := continuous_quot_mk.comp hr }, fun y => rfl⟩
  rintro ⟨y⟩
  have h : 1 - y.1 0 ^ 2 = y.1 1 ^ 2 := by linarith [circle_eq y]
  rcases le_total 0 (y.1 1) with h0 | h0
  · refine Quot.sound (Or.inl (circle_ext rfl ?_))
    show y.1 1 = √(1 - y.1 0 ^ 2)
    rw [h, Real.sqrt_sq h0]
  · refine Quot.sound (Or.inr (circle_ext rfl ?_))
    show y.1 1 = -√(1 - y.1 0 ^ 2)
    rw [h, Real.sqrt_sq_eq_abs, abs_of_nonpos h0, neg_neg]

/-- The circle modulo the antipodes is a circle, by `(x, z) ↦ (x² - z², 2xz)`. -/
theorem circle_mod_antipodes : ∃ H : (Quot fun y y' : circle => y' = y ∨ y' = antipode y) ≃ₜ circle, ∀ y : circle, (H (Quot.mk _ y)).1 = ![y.1 0 ^ 2 - y.1 1 ^ 2, 2 * y.1 0 * y.1 1] := by
  let f : circle → circle := fun y => ⟨![y.1 0 ^ 2 - y.1 1 ^ 2, 2 * y.1 0 * y.1 1], by
    show (y.1 0 ^ 2 - y.1 1 ^ 2) ^ 2 + (2 * y.1 0 * y.1 1) ^ 2 = 1
    have := circle_eq y
    calc _ = (y.1 0 ^ 2 + y.1 1 ^ 2) ^ 2 := by ring
      _ = 1 := by rw [this, one_pow]⟩
  have c0 : Continuous fun y : circle => y.1 0 := (continuous_apply 0).comp continuous_subtype_val
  have c1 : Continuous fun y : circle => y.1 1 := (continuous_apply 1).comp continuous_subtype_val
  have hf : Continuous f := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact (c0.pow 2).sub (c1.pow 2)
    · exact (continuous_const.mul c0).mul c1
  have inv : ∀ y y' : circle, (y' = y ∨ y' = antipode y) → f y = f y' := by
    rintro y y' (rfl | rfl)
    · rfl
    · refine circle_ext ?_ ?_
      · show y.1 0 ^ 2 - y.1 1 ^ 2 = (-y.1 0) ^ 2 - (-y.1 1) ^ 2; ring
      · show 2 * y.1 0 * y.1 1 = 2 * (-y.1 0) * (-y.1 1); ring
  let F : (Quot fun y y' : circle => y' = y ∨ y' = antipode y) → circle := Quot.lift f inv
  have hF : Continuous F := continuous_quot_lift _ hf
  have cc : CompactSpace circle := isCompact_iff_compactSpace.1 (by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const) ((Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset fun y hy => ?_)
    have hy : y 0 ^ 2 + y 1 ^ 2 = 1 := hy
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    fin_cases i
    · show y 0 ^ 2 ≤ 1; nlinarith [sq_nonneg (y 1)]
    · show y 1 ^ 2 ≤ 1; nlinarith [sq_nonneg (y 0)])
  have inj : Function.Injective F := by
    rintro ⟨y⟩ ⟨y'⟩ h
    have e0 : y.1 0 ^ 2 - y.1 1 ^ 2 = y'.1 0 ^ 2 - y'.1 1 ^ 2 := congrArg (fun q : circle => q.1 0) h
    have e1 : 2 * y.1 0 * y.1 1 = 2 * y'.1 0 * y'.1 1 := congrArg (fun q : circle => q.1 1) h
    have a := circle_eq y
    have a' := circle_eq y'
    have k0 : y'.1 0 ^ 2 = y.1 0 ^ 2 := by linarith
    have k1 : y'.1 1 ^ 2 = y.1 1 ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 k0 with p | p
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 k1 with q | q
      · exact Quot.sound (Or.inl (circle_ext p q))
      · rw [p, q] at e1
        have z : y.1 0 * y.1 1 = 0 := by linarith
        rcases mul_eq_zero.1 z with z | z
        · exact Quot.sound (Or.inr (circle_ext (by rw [p]; show y.1 0 = -y.1 0; rw [z, neg_zero]) q))
        · exact Quot.sound (Or.inl (circle_ext p (by rw [q, z, neg_zero])))
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 k1 with q | q
      · rw [p, q] at e1
        have z : y.1 0 * y.1 1 = 0 := by linarith
        rcases mul_eq_zero.1 z with z | z
        · exact Quot.sound (Or.inl (circle_ext (by rw [p, z, neg_zero]) q))
        · exact Quot.sound (Or.inr (circle_ext p (by rw [q]; show y.1 1 = -y.1 1; rw [z, neg_zero])))
      · exact Quot.sound (Or.inr (circle_ext p q))
  have sur : Function.Surjective F := by
    intro q
    have hq := circle_eq q
    have bd := abs_le.1 ((sq_le_one_iff_abs_le_one (q.1 0)).1 (by nlinarith [sq_nonneg (q.1 1)]))
    have p1 : 0 ≤ (1 + q.1 0) / 2 := by linarith
    have p2 : 0 ≤ (1 - q.1 0) / 2 := by linarith
    -- `x = √((1+a)/2)` and `z = ±√((1-a)/2)`
    have key : 2 * √((1 + q.1 0) / 2) * √((1 - q.1 0) / 2) = |q.1 1| := by
      rw [mul_assoc, ← Real.sqrt_mul p1, ← Real.sqrt_sq_eq_abs, show (1 + q.1 0) / 2 * ((1 - q.1 0) / 2) = q.1 1 ^ 2 / 2 ^ 2 by linarith, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rcases le_total 0 (q.1 1) with h0 | h0
    · refine ⟨Quot.mk _ ⟨![√((1 + q.1 0) / 2), √((1 - q.1 0) / 2)], ?_⟩, circle_ext ?_ ?_⟩
      · show √((1 + q.1 0) / 2) ^ 2 + √((1 - q.1 0) / 2) ^ 2 = 1
        rw [Real.sq_sqrt p1, Real.sq_sqrt p2]; ring
      · show √((1 + q.1 0) / 2) ^ 2 - √((1 - q.1 0) / 2) ^ 2 = q.1 0
        rw [Real.sq_sqrt p1, Real.sq_sqrt p2]; ring
      · show 2 * √((1 + q.1 0) / 2) * √((1 - q.1 0) / 2) = q.1 1
        rw [key, abs_of_nonneg h0]
    · refine ⟨Quot.mk _ ⟨![√((1 + q.1 0) / 2), -√((1 - q.1 0) / 2)], ?_⟩, circle_ext ?_ ?_⟩
      · show √((1 + q.1 0) / 2) ^ 2 + (-√((1 - q.1 0) / 2)) ^ 2 = 1
        rw [neg_sq, Real.sq_sqrt p1, Real.sq_sqrt p2]; ring
      · show √((1 + q.1 0) / 2) ^ 2 - (-√((1 - q.1 0) / 2)) ^ 2 = q.1 0
        rw [neg_sq, Real.sq_sqrt p1, Real.sq_sqrt p2]; ring
      · show 2 * √((1 + q.1 0) / 2) * -√((1 - q.1 0) / 2) = q.1 1
        rw [mul_neg, key, abs_of_nonpos h0, neg_neg]
  exact ⟨hF.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨inj, sur⟩), fun y => rfl⟩

/-- **Example 7.1, second paragraph, and Figure 15.** The interval `[-1,1]` is `{x : 1 - x² ≥ 0}`. For each `N` there is a `4`-polytope `v` with more than `N` vertices and exactly two automorphisms, `1` and `σ`, whose shape space with
names is the circle `x² + z² = 1` (`Θ`) and whose shape space without names is `[-1,1]` (`Θ₀`); to forget the names is `(x,z) ↦ x`. `σ` acts by `(x,z) ↦ (x,-z)`, so it exchanges the two halves of the circle. It fixes exactly two classes, those
over `(1,0)` and `(-1,0)`, and only the realizations in these two classes have a projective symmetry other than the identity. Both end points of the interval are classes of symmetric polytopes: `diag(-1,-1,1,1)` takes the vertex `a` of the
realization `W(±1,0)` to its vertex `σ(a)`. -/
theorem closed_interval : {x : ℝ | 0 ≤ 1 - x ^ 2} = Icc (-1) 1 ∧ ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V) (Θ : ShapeSpace v ≃ₜ circle) (Θ₀ : ShapeSpace₀ v ≃ₜ Icc (-1 : ℝ) 1) (W : circle → Realization v),
    N < Fintype.card V ∧ IsPolytope v ∧ σ ≠ 1 ∧ (∀ τ : Equiv.Perm V, IsCombIso v v τ ↔ τ = 1 ∨ τ = σ) ∧ Continuous W ∧ (∀ y, Θ (cls (W y)) = y) ∧
    (∀ w w' : Realization v, IsRenamed σ w w' → Θ (cls w') = upsideDown (Θ (cls w))) ∧
    (∀ w : Realization v, (Θ₀ (cls₀ w) : ℝ) = (Θ (cls w)).1 0) ∧
    (∀ w w' : Realization v, IsRenamed σ w w' → (cls w' = cls w ↔ Θ (cls w) = endPoint 1 ∨ Θ (cls w) = endPoint (-1))) ∧
    (∀ w : Realization v, (∃ τ : Equiv.Perm V, τ ≠ 1 ∧ IsProjIso w.1 w.1 τ) ↔ Θ (cls w) = endPoint 1 ∨ Θ (cls w) = endPoint (-1)) ∧
    ∀ u : ℤˣ, (Θ₀ (cls₀ (W (endPoint u))) : ℝ) = ((u : ℤ) : ℝ) ∧ ∀ (a : V) (k : Fin 4), (![-1, -1, 1, 1] : Fin 4 → ℝ) k * (W (endPoint u)).1 a k = (W (endPoint u)).1 (σ a) k := by
  refine ⟨?_, fun N => ?_⟩
  · ext x
    rw [mem_ofPred_eq, sub_nonneg, sq_le_one_iff_abs_le_one, abs_le]; rfl
  obtain ⟨V, fV, v, σ, Θ, Θ₀, W, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := two_elements le_rfl signRep signRep_injective signRep_not_reflection upsideDown upsideDown_two
    ![MvPolynomial.X 0, -MvPolynomial.X 1] (fun y j => by fin_cases j <;> simp [upsideDown]) N
  obtain ⟨H, hH⟩ := halves
  have fg : ∀ w : Realization v, ((Θ₀.trans H) (cls₀ w) : ℝ) = (Θ (cls w)).1 0 := fun w => (congrArg (fun q => (H q : ℝ)) (h8 w)).trans (hH _)
  refine ⟨V, fV, v, σ, Θ, Θ₀.trans H, W, h1, h2, h3, h4, h5, h6, h7, fg, fun w w' h => ?_, fun w => ?_, fun u => ⟨?_, fun a k => ?_⟩⟩
  · rw [← symmetry_iff_fixed h, h10, upsideDown_fixed]
  · rw [← upsideDown_fixed, ← h10]
    refine ⟨fun ⟨τ, t1, ht⟩ => ?_, fun h => ⟨σ, h3, h⟩⟩
    rcases (h4 τ).1 (symmetry_mem_aut w ht) with e | e
    exacts [absurd e t1, e ▸ ht]
  · rw [fg, h6]; rfl
  · have h := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x k) (h9 (endPoint u) a)
    rw [(upsideDown_fixed _).2 (by rcases Int.units_eq_one_or u with rfl | rfl; exacts [Or.inl rfl, Or.inr rfl])] at h
    refine Eq.trans ?_ h
    show _ = (((![-1, -1, 1, 1] : Fin 4 → ℤˣ) k : ℤ) : ℝ) * (W (endPoint u)).1 a k
    fin_cases k <;> simp

/-- **Example 7.1, second paragraph, the other action.** For `d ≥ 4` and each `N` there is a `d`-polytope `v` with more than `N` vertices and exactly two automorphisms, `1` and `σ`, whose shape space with names is the circle, and `σ` acts on it by
`(x,z) ↦ (-x,-z)`. The shape space without names is again a circle; to forget the names is `(x,z) ↦ (x² - z², 2xz)`. No realization has a projective symmetry that moves a vertex. -/
theorem antipodal_circle (d : ℕ) (hd : 4 ≤ d) (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (σ : Equiv.Perm V) (Θ : ShapeSpace v ≃ₜ circle) (Θ₀ : ShapeSpace₀ v ≃ₜ circle),
    N < Fintype.card V ∧ IsPolytope v ∧ σ ≠ 1 ∧ (∀ τ : Equiv.Perm V, IsCombIso v v τ ↔ τ = 1 ∨ τ = σ) ∧
    (∀ w w' : Realization v, IsRenamed σ w w' → Θ (cls w') = antipode (Θ (cls w))) ∧
    (∀ w : Realization v, (Θ₀ (cls₀ w)).1 = ![(Θ (cls w)).1 0 ^ 2 - (Θ (cls w)).1 1 ^ 2, 2 * (Θ (cls w)).1 0 * (Θ (cls w)).1 1]) ∧
    ∀ (w : Realization v) (τ : Equiv.Perm V), IsProjIso w.1 w.1 τ → ∀ a, τ a = a := by
  let R : ℤˣ →* O d := (PT4.Cor.sg d).comp ((Short4.A.dg 1 d).comp (Pi.constMonoidHom (Fin 1) ℤˣ))
  have hR : Function.Injective R := ((PT4.Cor.sg_inj _).comp (Short4.A.dg_inj (by omega))).comp fun a b h => congrFun h 0
  obtain ⟨V, fV, v, σ, Θ, Θ₀, W, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := two_elements hd R hR (fun u => Short4.A.sg_noref (Short4.A.dg_prod (by omega) _)) antipode antipode_two
    ![-MvPolynomial.X 0, -MvPolynomial.X 1] (fun y j => by fin_cases j <;> simp [antipode]) N
  obtain ⟨H, hH⟩ := circle_mod_antipodes
  refine ⟨V, fV, v, σ, Θ, Θ₀.trans H, h1, h2, h3, h4, h7, fun w => (congrArg (fun q => (H q).1) (h8 w)).trans (hH _), fun w τ ht a => ?_⟩
  rcases (h4 τ).1 (symmetry_mem_aut w ht) with e | e
  · rw [e]; rfl
  · exact absurd ((h10 w).1 (e ▸ ht)) (antipode_ne _)

end NamelessShapes.Examples
