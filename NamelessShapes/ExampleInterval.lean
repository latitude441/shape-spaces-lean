/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.Solution

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Example 7.1 of the paper on shape spaces: the interval [0,1)

=== HAND PROOF
Printed: The simplest case is the interval [0,1], or [0,1). By Theorem B it is the shape space of no polytope with names. The proof of Theorem A (i) shows how it occurs without names. Write [0,1) as {x : x ≥ 0, x < 1}. The space with names is the parabola arc {(x,z) : z² = x, x < 1}, an open interval. The group with two elements acts by z ↦ -z. The polytope has exactly two automorphisms. For d = 4 the matrix ρ = diag(-1,-1,1,1), by which this proof represents the group, takes the chosen realization W(x,z) to W(x,-z), and the vertices are permuted by the second automorphism. For z ≠ 0 these are two classes with names and one class without names. For z = 0 the realization W(0,0) has the symmetry ρ. The end point 0 of [0,1) is thus the class of a symmetric polytope.

1. With names. [0,1] is not a shape space with names by Theorem B. The star with one leg is [0,1) (`star_one`). By Theorem B (i), applied to the open subset that is the whole space, [0,1) is not a shape space with names, because 1 is odd.

2. Without names. [0,1] occurs in dimension 4 by Theorem B. For [0,1) let S be the arc z² = x, x < 1. It is a basic set, and (x,z) ↦ z is a homeomorphism from S to (-1,1) with the inverse z ↦ (z²,z). The group {1,-1} acts on S by z ↦ -z.

3. The matrix ρ = diag(-1,-1,1,1) is not a reflection. Let ρ be the reflection in the hyperplane orthogonal to a ≠ 0. Then ρa = -a, so the last two coordinates of a are 0. The vector (a_2, -a_1, 0, 0) is orthogonal to a, so ρ fixes it, and it is 0. So a = 0, a contradiction. The identity is not a reflection. So Theorem D applies to the group {1,-1}, to S and to the empty family of marked faces. It gives a 4-polytope P with more than N vertices, an isomorphism s from {1,-1} to the group of the automorphisms of P, a homeomorphism Θ from M(P) to S and realizations W(y) with the following properties: W is continuous, W(y) is in the class Θ⁻¹(y), Θ takes the change of the names by s(g) to the action of g, and ρ takes the vertex a of W(y) to the vertex s(-1)(a) of W(-1 · y).

4. The quotient of S by the group is [0,1), by (x,z) ↦ x: two points of S with the same x have the same z² and so they are in one orbit, and x ↦ (x, √x) is continuous (`orbits`). The space M_0(P) is the quotient of M(P) by the automorphisms, so it is homeomorphic to S/{1,-1} = [0,1), and to forget the names is the map (x,z) ↦ x.

5. For z ≠ 0 the points (x,z) and (x,-z) are different and have the same x. So W(x,z) and W(x,-z) are in different classes with names and in the same class without names, and each class with names in this class without names is one of the two. The point (0,0) is fixed by z ↦ -z. So ρ takes the vertex a of W(0,0) to the vertex s(-1)(a) of W(0,0). The class of W(0,0) without names is the point 0 of [0,1).

=== STATEMENTS
* example_7_1 : all claims of the printed example. `IsIntervalPolytope` lists the claims about one 4-polytope; for each N there is one with more than N vertices.
  Reader verdict: SAME as the printed Example 7.1, with one clause for each sentence. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
Differences between the statement and the paper: (1) "It is the shape space of no polytope with names" is stated for polytopes of each dimension d. (2) That [0,1] occurs without names is stated for d = 4 only; the paper does not say in which dimension. (3) A point of the arc is a function y on {0, 1} with x = y 0 and z = y 1. (4) The sentence that the proof of Theorem A (i) shows how [0,1) occurs is not a mathematical claim. The construction itself is the last part of the statement.
-/

open Set Topology

namespace NamelessShapes.Examples

open NamelessShapes.Challenge

/-! ## The parabola arc and its flip -/

/-- The parabola arc `z² = x`, `x < 1`; the point `y` has the coordinates `x = y 0` and `z = y 1`. -/
def arc : Set (Fin 2 → ℝ) := {y | y 1 ^ 2 = y 0 ∧ y 0 < 1}

/-- The map `(x, z) ↦ (x, -z)` of the arc. -/
def flip (y : arc) : arc := ⟨![y.1 0, -y.1 1], by
  have h := y.2
  exact ⟨by simpa using h.1, by simpa using h.2⟩⟩

@[simp] theorem flip_zero (y : arc) : (flip y).1 0 = y.1 0 := rfl
@[simp] theorem flip_one (y : arc) : (flip y).1 1 = -y.1 1 := rfl

theorem arc_ext {y y' : arc} (h0 : y.1 0 = y'.1 0) (h1 : y.1 1 = y'.1 1) : y = y' :=
  Subtype.ext (funext fun i => by fin_cases i <;> assumption)

@[simp] theorem flip_flip (y : arc) : flip (flip y) = y := arc_ext rfl (by simp)

/-- The point `(0, 0)` of the arc. -/
def vertexPoint : arc := ⟨![0, 0], by simp [arc]⟩

theorem arc_basic : IsBasic arc :=
  ⟨{MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0}, {1 - MvPolynomial.X 0}, by ext y; simp [arc, sub_eq_zero]⟩

/-- The arc is an open interval: `(x, z) ↦ z`. -/
def arcInterval : arc ≃ₜ Ioo (-1 : ℝ) 1 where
  toFun y := ⟨y.1 1, by
    have h := y.2
    exact abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (by rw [h.1]; exact h.2))⟩
  invFun z := ⟨![z.1 ^ 2, z.1], by
    refine ⟨by simp, ?_⟩
    show z.1 ^ 2 < 1
    exact (sq_lt_one_iff_abs_lt_one _).2 (abs_lt.2 z.2)⟩
  left_inv y := arc_ext y.2.1 rfl
  right_inv z := rfl
  continuous_toFun := by
    have : Continuous fun y : arc => y.1 1 := (continuous_apply 1).comp continuous_subtype_val
    exact this.subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · show Continuous fun z : Ioo (-1 : ℝ) 1 => z.1 ^ 2
      fun_prop
    · exact continuous_subtype_val

/-- The group `{1, -1}` acts on the arc by the sign of `z`. -/
@[instance_reducible] noncomputable def signAction : MulAction ℤˣ arc where
  smul g y := if g = 1 then y else flip y
  one_smul y := ite_eq_left rfl
  mul_smul g h y := by
    show (if g * h = 1 then y else flip y) = if g = 1 then (if h = 1 then y else flip y) else flip (if h = 1 then y else flip y)
    rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl <;> simp

attribute [local instance] signAction

theorem one_act (y : arc) : (1 : ℤˣ) • y = y := one_smul _ y

theorem neg_act (y : arc) : (-1 : ℤˣ) • y = flip y := ite_eq_right (by decide)

theorem acts : ActsByBasicMaps ℤˣ arc := fun g => by
  refine PT4.Cor.poly_basic arc_basic (fun j => if g = 1 then MvPolynomial.X j else ![MvPolynomial.X 0, -MvPolynomial.X 1] j) fun y j => ?_
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [one_act]; simp
  · rw [neg_act]; fin_cases j <;> simp

/-- The matrix `ρ = diag(-1, -1, 1, 1)`, and the identity. -/
noncomputable def signRep : ℤˣ →* O 4 where
  toFun u := PT4.Cor.sg 4 ![u, u, 1, 1]
  map_one' := by
    rw [show (![1, 1, 1, 1] : Fin 4 → ℤˣ) = 1 from by ext i; fin_cases i <;> rfl, map_one]
  map_mul' _ _ := by
    rw [← map_mul]; congr 1; ext i; fin_cases i <;> simp

theorem signRep_apply (u : ℤˣ) (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) : signRep u x i = (((![u, u, 1, 1] : Fin 4 → ℤˣ) i : ℤ) : ℝ) * x i := rfl

theorem signRep_injective : Function.Injective signRep := fun _ _ h => congrFun (PT4.Cor.sg_inj 4 h) 0

/-- `ρ` is not a reflection, and the identity is not one. -/
theorem signRep_not_reflection (u : ℤˣ) : ¬ IsReflection (signRep u) := by
  rintro ⟨a, ha, h⟩
  have fix : ∀ x : EuclideanSpace ℝ (Fin 4), inner ℝ a x = 0 → signRep u x = x := fun x hx => by
    rw [h]; exact (Submodule.reflection_eq_self_iff _).2 (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hx)
  have neg : signRep u a = -a := by
    rw [h]; exact Submodule.reflection_orthogonalComplement_singleton_eq_neg a
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [map_one] at neg
    refine ha ?_
    ext i
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x i) (show a = -a from neg)
    simp only [PiLp.neg_apply] at this
    show a i = 0
    linarith
  · have k := fun i => congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x i) neg
    simp only [signRep_apply, PiLp.neg_apply] at k
    have a2 : a 2 = 0 := by have := k 2; simp at this; linarith
    have a3 : a 3 = 0 := by have := k 3; simp at this; linarith
    have := fix (WithLp.toLp 2 ![a 1, -a 0, 0, 0]) (by simp [PiLp.inner_apply, Fin.sum_univ_four]; ring)
    have m := fun i => congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x i) this
    simp only [signRep_apply] at m
    have a1 : a 1 = 0 := by have := m 0; simp at this; linarith
    have a0 : a 0 = 0 := by have := m 1; simp at this; linarith
    exact ha (by ext i; fin_cases i <;> assumption)

/-- The space of the orbits of the arc is `[0, 1)`, by `(x, z) ↦ x`. -/
theorem orbits : ∃ H : OrbitSpace ℤˣ arc ≃ₜ Ico (0 : ℝ) 1, ∀ y : arc, (H (Quot.mk _ y) : ℝ) = y.1 0 := by
  let f : arc → Ico (0 : ℝ) 1 := fun y => ⟨y.1 0, by rw [← y.2.1]; positivity, y.2.2⟩
  have hf : Continuous f := Continuous.subtype_mk ((continuous_apply 0).comp continuous_subtype_val) _
  have inv : ∀ y y' : arc, (∃ g : ℤˣ, g • y = y') → f y = f y' := by
    rintro y _ ⟨g, rfl⟩
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [one_act]
    · rw [neg_act]; rfl
  let r : Ico (0 : ℝ) 1 → arc := fun x => ⟨![x.1, √x.1], Real.sq_sqrt x.2.1, x.2.2⟩
  have hr : Continuous r := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact continuous_subtype_val
    · exact Real.continuous_sqrt.comp continuous_subtype_val
  refine ⟨{ toFun := Quot.lift f inv, invFun := fun x => Quot.mk _ (r x), left_inv := ?_, right_inv := fun x => rfl
            continuous_toFun := continuous_quot_lift _ hf, continuous_invFun := continuous_quot_mk.comp hr }, fun y => rfl⟩
  rintro ⟨y⟩
  have h := y.2.1
  rcases le_total 0 (y.1 1) with h0 | h0
  · refine Quot.sound ⟨1, ?_⟩
    rw [one_act]
    refine arc_ext rfl ?_
    show √(y.1 0) = y.1 1
    rw [← h, Real.sqrt_sq h0]
  · refine Quot.sound ⟨-1, ?_⟩
    rw [neg_act]
    refine arc_ext rfl ?_
    show -√(y.1 0) = y.1 1
    rw [← h, Real.sqrt_sq_eq_abs, abs_of_nonpos h0, neg_neg]

/-- `[0, 1)` is the star with one leg. -/
theorem star_one : Nonempty (Star 1 ≃ₜ Ico (0 : ℝ) 1) :=
  ⟨{ toFun := Quot.lift (fun p => p.2) (by
        rintro ⟨i, x⟩ ⟨j, y⟩ (h | ⟨h, h'⟩)
        · exact congrArg Prod.snd h
        · exact Subtype.ext (h.trans h'.symm))
     invFun := fun x => Quot.mk _ (0, x)
     left_inv := by
        rintro ⟨i, x⟩
        rw [Subsingleton.elim i 0]
     right_inv := fun x => rfl
     continuous_toFun := continuous_quot_lift _ continuous_snd
     continuous_invFun := continuous_quot_mk.comp (Continuous.prodMk_right _) }⟩

/-! ## The example -/

/-- The clauses of Example 7.1 about one `4`-polytope `v`: `σ` is its second automorphism, `Θ` and `Θ₀` are the homeomorphisms from its two shape spaces to the arc and to `[0,1)`, and `W y` is the chosen realization
in the class `Θ⁻¹(y)`. -/
structure IsIntervalPolytope {V : Type} (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V) (Θ : ShapeSpace v ≃ₜ arc) (Θ₀ : ShapeSpace₀ v ≃ₜ Ico (0 : ℝ) 1) (W : arc → Realization v) : Prop where
  /-- The polytope has exactly two automorphisms, the identity and `σ`. -/
  ne_one : σ ≠ 1
  automorphisms : ∀ τ : Equiv.Perm V, IsCombIso v v τ ↔ τ = 1 ∨ τ = σ
  /-- `W y` is in the class of `y` and depends continuously on `y`. -/
  continuous : Continuous W
  inClass : ∀ y, Θ (cls (W y)) = y
  /-- The second automorphism acts on the space with names by `z ↦ -z`. -/
  action : ∀ w w' : Realization v, IsRenamed σ w w' → Θ (cls w') = flip (Θ (cls w))
  /-- To forget the names is the map `(x, z) ↦ x`. -/
  forget : ∀ w : Realization v, (Θ₀ (cls₀ w) : ℝ) = (Θ (cls w)).1 0
  /-- `diag(-1, -1, 1, 1)` takes the vertex `a` of `W(x, z)` to the vertex `σ a` of `W(x, -z)`. -/
  matrix : ∀ (y : arc) (a : V) (k : Fin 4), (![-1, -1, 1, 1] : Fin 4 → ℝ) k * (W y).1 a k = (W (flip y)).1 (σ a) k
  /-- For `z ≠ 0` the realizations `W(x, z)` and `W(x, -z)` are in two classes with names and in one class without names, and this class without names consists of these two classes. -/
  two_classes : ∀ y : arc, y.1 1 ≠ 0 → cls (W y) ≠ cls (W (flip y)) ∧ cls₀ (W y) = cls₀ (W (flip y)) ∧
    ∀ w : Realization v, cls₀ w = cls₀ (W y) ↔ cls w = cls (W y) ∨ cls w = cls (W (flip y))
  /-- `diag(-1, -1, 1, 1)` is a symmetry of `W(0, 0)`. -/
  symmetric : ∀ (a : V) (k : Fin 4), (![-1, -1, 1, 1] : Fin 4 → ℝ) k * (W vertexPoint).1 a k = (W vertexPoint).1 (σ a) k
  /-- The end point `0` of `[0, 1)` is the class of `W(0, 0)`. -/
  endPoint : (Θ₀ (cls₀ (W vertexPoint)) : ℝ) = 0

/-- **Example 7.1**, as a proposition. The intervals `[0,1]` and `[0,1)` are the shape space with names of no polytope. Both are shape spaces without names of `4`-polytopes. The arc `z² = x`, `x < 1` is a basic set and an
open interval. For each `N` there is a `4`-polytope with more than `N` vertices whose shape space with names is the arc, and which has all the properties of `IsIntervalPolytope`; its shape space without names is `[0,1)`. -/
def Example_7_1 : Prop :=
  (∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → IsEmpty (ShapeSpace v ≃ₜ Icc (0 : ℝ) 1) ∧ IsEmpty (ShapeSpace v ≃ₜ Ico (0 : ℝ) 1)) ∧
  (∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ Icc (0 : ℝ) 1)) ∧
  IsBasic arc ∧ Nonempty (arc ≃ₜ Ioo (-1 : ℝ) 1) ∧ {x : ℝ | 0 ≤ x ∧ x < 1} = Ico 0 1 ∧
  ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V) (Θ : ShapeSpace v ≃ₜ arc) (Θ₀ : ShapeSpace₀ v ≃ₜ Ico (0 : ℝ) 1) (W : arc → Realization v),
    N < Fintype.card V ∧ IsPolytope v ∧ IsIntervalPolytope v σ Θ Θ₀ W

theorem interval_polytope (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (σ : Equiv.Perm V) (Θ : ShapeSpace v ≃ₜ arc) (Θ₀ : ShapeSpace₀ v ≃ₜ Ico (0 : ℝ) 1) (W : arc → Realization v),
    N < Fintype.card V ∧ IsPolytope v ∧ IsIntervalPolytope v σ Θ Θ₀ W := by
  let _ : MulAction ℤˣ Empty := { smul := fun _ j => j, one_smul := fun j => j.elim, mul_smul := fun _ _ j => j.elim }
  obtain ⟨V, fV, v, s, Θ, W, -, h1, h2, h3, -⟩ := NamelessShapes.Solution.theorem_D 4 le_rfl ℤˣ signRep signRep_injective (Fin 2) arc arc_basic ⟨_, vertexPoint.2⟩ acts
    (fun _ g hg => (signRep_not_reflection g hg).elim) Empty (fun _ j => j.elim) (fun _ => Empty) (fun _ => 0) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
    (fun j => j.elim) (fun j => j.elim) (fun _ j => j.elim) (fun _ j => j.elim) (fun _ j => j.elim) (fun _ j => j.elim) N
  obtain ⟨T, hT⟩ := PT4.Cor.names_forgotten (G := ℤˣ) s Θ h3.equivariant
  obtain ⟨H, hH⟩ := orbits
  let σ : Equiv.Perm V := (s (-1) : Equiv.Perm V)
  let Θ₀ : ShapeSpace₀ v ≃ₜ Ico (0 : ℝ) 1 := T.trans H
  have cW : ∀ y, Θ (cls (W y)) = y := fun y => by rw [h3.inClass, Θ.apply_symm_apply]
  have act : ∀ w w' : Realization v, IsRenamed σ w w' → Θ (cls w') = flip (Θ (cls w)) := fun w w' h => (h3.equivariant (-1) w w' h).trans (neg_act _)
  have fg : ∀ w : Realization v, (Θ₀ (cls₀ w) : ℝ) = (Θ (cls w)).1 0 := fun w => (congrArg (fun q => (H q : ℝ)) (hT w)).trans (hH _)
  have mat : ∀ (y : arc) (a : V) (k : Fin 4), (![-1, -1, 1, 1] : Fin 4 → ℝ) k * (W y).1 a k = (W (flip y)).1 (σ a) k := fun y a k => by
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x k) (h3.isometry (-1) y a)
    rw [neg_act] at h
    refine Eq.trans ?_ h
    show _ = (((![-1, -1, 1, 1] : Fin 4 → ℤˣ) k : ℤ) : ℝ) * (W y).1 a k
    fin_cases k <;> simp
  have fix : flip vertexPoint = vertexPoint := arc_ext rfl (by simp [vertexPoint])
  have same : ∀ w w' : Realization v, cls₀ w = cls₀ w' ↔ (Θ (cls w)).1 0 = (Θ (cls w')).1 0 := fun w w' => by
    rw [← fg, ← fg, Subtype.coe_inj, Θ₀.injective.eq_iff]
  refine ⟨V, fV, v, σ, Θ, Θ₀, W, h1, h2, ?_, fun τ => ?_, h3.continuous, cW, act, fg, mat, fun y hy => ⟨fun h => ?_, ?_, fun w => ?_⟩, fun a k => ?_, ?_⟩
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
  · have := congrArg (fun c => (Θ c).1 1) h
    simp only [cW, flip_one] at this
    exact hy (by linarith)
  · rw [same, cW, cW, flip_zero]
  · rw [same, cW, ← Θ.injective.eq_iff, ← Θ.injective.eq_iff, cW, cW]
    constructor
    · intro h
      have h2 : (Θ (cls w)).1 1 ^ 2 = y.1 1 ^ 2 := by rw [(Θ (cls w)).2.1, y.2.1, h]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
      exacts [Or.inl (arc_ext h h3), Or.inr (arc_ext h h3)]
    · rintro (h | h) <;> rw [h]
      rfl
  · have := mat vertexPoint a k
    rwa [fix] at this
  · rw [fg, cW]; rfl

/-- **Example 7.1.** -/
theorem example_7_1 : Example_7_1 := by
  refine ⟨fun d V _ v hv => ⟨(NamelessShapes.Solution.theorem_B 1 le_rfl).2.1 d V v hv, ⟨fun H => ?_⟩⟩, fun N => ((NamelessShapes.Solution.theorem_B 1 le_rfl).2.2.2 4 le_rfl N).2,
    arc_basic, ⟨arcInterval⟩, rfl, interval_polytope⟩
  obtain ⟨S⟩ := star_one
  exact ((NamelessShapes.Solution.theorem_B 1 le_rfl).1 odd_one d V v hv univ isOpen_univ).false ((Homeomorph.Set.univ _).trans (H.trans S.symm))

end NamelessShapes.Examples
