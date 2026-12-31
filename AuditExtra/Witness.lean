/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import AuditExtra.Sanity
public import AuditExtra.Solution

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The hypotheses of the main statements can hold

`X_witness` says that there are objects that satisfy the hypotheses of the statement `X`, so `X` is not empty. The theorems `inner_...` do the same for
hypotheses that stand inside a conjunction. They test the statements; they are not claims of the paper.
-/

namespace AuditExtra.Witness

open NamelessShapes.Challenge AuditExtra.Challenge AuditExtra.Sanity MvPolynomial

/-- the half-turn `x ↦ -x` of `ℝ^4` is no reflection -/
theorem neg_not_reflection : ¬ IsReflection (d := 4) (LinearIsometryEquiv.neg ℝ) := by
  rintro ⟨a, ha, h⟩
  have h1 : point ![-a 1, a 0, -a 3, a 2] ∈ (Submodule.span ℝ {a})ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [PiLp.inner_apply, Fin.sum_univ_four]
    ring
  have h2 := Submodule.reflection_mem_subspace_eq_self h1
  rw [← h] at h2
  have h3 := eq_zero_of_eq_neg (E := EuclideanSpace ℝ (Fin 4)) h2.symm
  have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) h3
  have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) h3
  have e2 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) h3
  have e3 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) h3
  simp at e0 e1 e2 e3
  exact ha (by ext i; fin_cases i <;> simp [e0, e1, e2, e3])

theorem neg_ne_one : (LinearIsometryEquiv.neg ℝ : O 4) ≠ 1 := fun h => by
  have := congrArg (fun r : O 4 => (r (EuclideanSpace.single 0 1)) 0) h
  simp at this
  linarith

theorem neg_mul_neg : (LinearIsometryEquiv.neg ℝ : O 4) * LinearIsometryEquiv.neg ℝ = 1 := by
  ext x
  simp

/-- the group `{1, -1}` in `O(4)` -/
noncomputable def sgn : ℤˣ →* O 4 where
  toFun u := if u = 1 then 1 else LinearIsometryEquiv.neg ℝ
  map_one' := if_pos rfl
  map_mul' u u' := by
    have h : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or u' with rfl | rfl <;> simp [h, neg_mul_neg]

theorem sgn_neg : sgn (-1) = LinearIsometryEquiv.neg ℝ := by
  show (if (-1 : ℤˣ) = 1 then (1 : O 4) else LinearIsometryEquiv.neg ℝ) = _
  exact if_neg (by decide)

theorem sgn_injective : Function.Injective sgn := by
  refine (injective_iff_map_eq_one _).2 fun u hu => ?_
  rcases Int.units_eq_one_or u with rfl | rfl
  · rfl
  · exact absurd (sgn_neg.symm.trans hu) neg_ne_one

theorem sgn_free (u : ℤˣ) : ¬ IsReflection (sgn u) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [map_one]; exact not_isReflection_one
  · rw [sgn_neg]; exact neg_not_reflection

theorem isBasic_line : IsBasic line := isBasic_univ

theorem line_nonempty : line.Nonempty := ⟨0, trivial⟩

/-! ## The closures that the tool asks for -/

theorem theorem_B_witness : ∃ m : ℕ, 1 ≤ m := ⟨1, le_rfl⟩

theorem theorem_C_witness : ∃ d : ℕ, 4 ≤ d ∧ ∃ (G : Type) (_ : Group G), Finite G := ⟨4, le_rfl, ℤˣ, inferInstance, inferInstance⟩

/-- Theorem D: the group `{1, -1}` acts on the line by the sign, and `J` is the group itself, with one marked vertex for each element. -/
theorem theorem_D_witness : ∃ d : ℕ, 4 ≤ d ∧ ∃ (G : Type) (_ : Group G), Finite G ∧ ∃ ρ : G →* O d, Function.Injective ρ ∧
    ∃ ν : Type, Finite ν ∧ ∃ (S : Set (ν → ℝ)) (_ : MulAction G S), IsBasic S ∧ S.Nonempty ∧ ActsByBasicMaps G S ∧
    (∀ g, IsReflection (ρ g) → ∀ y : S, g • y ≠ y) ∧
    ∃ J : Type, Finite J ∧ ∃ _ : MulAction G J, (∀ (h : G) (j : J), h • j = j → h = 1) ∧
    ∃ I : J → Type, (∀ j, Finite (I j)) ∧ ∃ (r : J → ℕ) (φ : ∀ j, I j → Fin (r j) → ℝ), (∀ j, r j < d) ∧ (∀ j, IsPolytope (φ j)) ∧
    ∃ F : ∀ j, S → Realization (φ j), (∀ j i a, IsBasicMap fun (y : S) (_ : Unit) => (F j y).1 i a) ∧
    ∃ (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j),
      (∀ h j i a, φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a)) ∧
      (∀ h j y i a, (F (h • j) (h • y)).1 i a = (F j y).1 (cast (eI h j) i) (Fin.cast (er h j) a)) ∧ ∃ _ : ℕ, True :=
  ⟨4, le_rfl, ℤˣ, inferInstance, inferInstance, sgn, sgn_injective, Unit, inferInstance, line, inferInstance, isBasic_line, line_nonempty, actsByBasicMaps_line,
    fun g h => absurd h (sgn_free g), ℤˣ, inferInstance, inferInstance, fun _ _ h => mul_eq_right.1 h, fun _ => Unit, fun _ => inferInstance, fun _ => 0, fun _ => pt,
    fun _ => by norm_num, fun _ => isPolytope_pt, fun _ _ => self pt isPolytope_pt, fun _ _ a => a.elim0, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ a => a.elim0, fun _ _ _ _ a => a.elim0, 0, trivial⟩

/-- Corollary 1.2: the polytope that Theorem D gives for the data above, and the identity map. -/
theorem corollary_1_2_witness : ∃ (G : Type) (_ : Group G) (d : ℕ) (ρ : G →* O d) (S : Type) (_ : TopologicalSpace S) (_ : MulAction G S) (V : Type), Finite V ∧
    ∃ (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v), IsEquivariant ρ v s Θ W ∧ VertexFixingIsIdentity v ∧
    ∃ (y : S) (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))), ∀ x ∈ convexHull ℝ (Set.range (W y).1), (g (1, x)).1 ≠ 0 := by
  obtain ⟨V, fV, v, s, Θ, W, -, -, -, h, -, -, -, h'⟩ := NamelessShapes.Solution.theorem_D_print 4 le_rfl ℤˣ sgn sgn_injective Unit line isBasic_line line_nonempty
    actsByBasicMaps_line (fun g h => absurd h (sgn_free g)) ℤˣ (fun _ _ h => mul_eq_right.1 h) (fun _ => Unit) (fun _ => 0) (fun _ => pt)
    (fun _ => by norm_num) (fun _ => isPolytope_pt) (fun _ _ => self pt isPolytope_pt) (fun _ _ a => a.elim0) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ a => a.elim0) (fun _ _ _ _ a => a.elim0) 0
  exact ⟨ℤˣ, inferInstance, 4, sgn, line, inferInstance, inferInstance, V, inferInstance, v, s, Θ, W, h, h', ⟨0, trivial⟩, LinearEquiv.refl ℝ _, fun x _ => by simp⟩

/-- Corollary 1.3 with an odd number of classes: `{1, -1}` in `O(4)` and `k = 3`. -/
theorem corollary_1_3_witness : ∃ d : ℕ, 4 ≤ d ∧ ∃ (G : Type) (_ : Group G), Finite G ∧ ∃ ρ : G →* O d, Function.Injective ρ ∧ ∃ k : ℕ, 1 ≤ k ∧
    (Even k ∨ ∀ g, ¬ IsReflection (ρ g)) ∧ ∃ _ : ℕ, True :=
  ⟨4, le_rfl, ℤˣ, inferInstance, inferInstance, sgn, sgn_injective, 3, by norm_num, .inr sgn_free, 0, trivial⟩

/-- the five vertices of `pent h` have rational coordinates if `h` is rational -/
theorem pent_rational (x : ℝ) (h : ℚ) (hx : x = h) (i : Fin 5) (a : Fin 2) : ∃ q : ℚ, pent x i a = q :=
  ⟨(![![0, 0], ![2, 0], ![2, 2], ![0, 2], ![1, h]] : Fin 5 → Fin 2 → ℚ) i a, by subst hx; fin_cases i <;> fin_cases a <;> simp [pent]⟩

/-- Corollary 1.4: `ρ = -1` and two pentagons with different shapes. -/
theorem corollary_1_4_witness : ∃ d : ℕ, 4 ≤ d ∧ ∃ r : O d, r * r = 1 ∧ r ≠ 1 ∧ ∃ I : Type, Finite I ∧ ∃ k : ℕ, k < d ∧ ∃ g : I → Fin k → ℝ, IsPolytope g ∧
    ∃ A B : Realization g, (∀ i a, ∃ q : ℚ, A.1 i a = q) ∧ (∀ i a, ∃ q : ℚ, B.1 i a = q) ∧ ∃ _ : ℕ, True :=
  ⟨4, le_rfl, LinearIsometryEquiv.neg ℝ, neg_mul_neg, neg_ne_one, Fin 5, inferInstance, 2, by norm_num, pent 3, isPolytope_pent (by norm_num),
    self (pent 3) (isPolytope_pent (by norm_num)), pentOther, pent_rational 3 3 (by norm_num), pent_rational 4 4 (by norm_num), 0, trivial⟩

/-- Theorem E: the product of two triangles. -/
theorem theorem_E_witness : ∃ (d : ℕ) (V : Type), Finite V ∧ ∃ v : V → Fin d → ℝ, IsPolytope v ∧ ∃ (w : Realization v) (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)),
    IsAffineReflection T ∧ T '' Set.range w.1 = Set.range w.1 := by
  obtain ⟨h, -, w, T, h1, h2, -⟩ := AuditExtra.Solution.Theorem_8_9.2 triangle triangle isPolytope_triangle isPolytope_triangle
  exact ⟨4, _, inferInstance, _, h, w, T, h1, h2⟩

/-! ## Hypotheses inside a conjunction -/

/-- Theorem A (i): the closed half-line, with one weak inequality. -/
theorem inner_A_i : ∃ (n k : ℕ) (E P : Finset (MvPolynomial (Fin n) ℚ)) (g : Fin k → MvPolynomial (Fin n) ℚ) (X : Set (Fin n → ℝ)),
    X = {x | (∀ f ∈ E, aeval x f = 0) ∧ (∀ j, 0 ≤ aeval x (g j)) ∧ ∀ h ∈ P, 0 < aeval x h} ∧ X.Nonempty ∧ k = 1 :=
  ⟨1, 1, ∅, ∅, fun _ => X 0, _, rfl, ⟨0, by simp⟩, rfl⟩

/-- Theorem A (ii): the segment as a complex, and the empty subcomplex. -/
theorem inner_A_ii : ∃ (n : ℕ) (ι : Type) (_ : Fintype ι) (K L : Set (Finset ι)), IsComplex K ∧ IsComplex L ∧ L ⊆ K ∧ (∀ F ∈ K, F.card ≤ n + 1) ∧ space K ≠ space L :=
  ⟨1, Fin 2, inferInstance, {F | F.Nonempty}, ∅, isComplex_simplex, isComplex_empty, Set.empty_subset _, fun F _ => by simpa using F.card_le_univ, fun h => by
    have : (![1, 0] : Fin 2 → ℝ) ∈ space {F : Finset (Fin 2) | F.Nonempty} := by
      rw [space_simplex]; exact ⟨fun i => by fin_cases i <;> simp, by simp⟩
    rw [h, space_empty] at this
    exact this⟩

/-- Theorem C, first part: `{1, -1}` in `O(4)`, on the line. -/
theorem inner_C : ∃ (G : Type) (_ : Group G) (_ : Finite G), (∃ ρ : G →* O 4, Function.Injective ρ ∧ ∀ g, ¬ IsReflection (ρ g)) ∧
    ∃ (ν : Type) (_ : Finite ν) (S : Set (ν → ℝ)) (_ : MulAction G S), IsBasic S ∧ S.Nonempty ∧ ActsByBasicMaps G S :=
  ⟨ℤˣ, inferInstance, inferInstance, ⟨sgn, sgn_injective, sgn_free⟩, Unit, inferInstance, line, inferInstance, isBasic_line, line_nonempty, actsByBasicMaps_line⟩

/-- Theorem 8.9, first part, and Theorem E with its compact component: the product of two triangles. -/
theorem inner_8_9 : IsPolytope (planeProduct triangle triangle) ∧ HasMirrorInCompactComponent (planeProduct triangle triangle) :=
  have h := AuditExtra.Solution.Theorem_8_9.2 triangle triangle isPolytope_triangle isPolytope_triangle
  ⟨h.1, h.2.2⟩

end AuditExtra.Witness
