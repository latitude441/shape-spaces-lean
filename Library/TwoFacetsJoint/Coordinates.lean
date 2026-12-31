/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.FacetForms

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
For a vector p with l2(p) = 1, l1(p) = -1 and a basis U_0..U_3 of l2 = 0 let co(z) be the coordinates of z in the basis p, U.

From two hyperplanes in R^5 to the coordinates of a slab.
The matrix with rows p, U is invertible: apply l2, then the independence of U. A form q on R^4 pulls back to R^5; a form q on R^5 gives the form q(p) tau + (q(U_i))_i. The tail is injective on the span of the list, which has dimension 4.

Notes on the statements. The coordinates (s, v) of the slab: g goes to (0, x), g' goes to (h(x'), x'). No cited theorem.

=== STATEMENTS
* co_0, co_1, co_fc, co_hpoly, co_fam : From two hyperplanes in R^5 to the coordinates of a slab. For a vector p with l2(p) = 1, l1(p) = -1 and a basis U_0..U_3 of l2 = 0 let co(z) be the coordinates of z in the basis p, U.
-/

/-! # Two facets joint: coordinates

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Jl

open PT4.Dm PT4.Jc PT4.Fdm

/-- the matrix with the rows p, U_0, .., U_3 -/
def Bm (p : EV 5) (U : Fin 4 → EV 5) : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of (Fin.cons p U : Fin 5 → EV 5)

theorem Bm_mul (p : EV 5) (U : Fin 4 → EV 5) (u : EV 5) : u ᵥ* Bm p U = u 0 • p + ∑ i, u (Fin.succ i) • U i := by
  funext a
  simp only [Matrix.vecMul, dotProduct, Bm, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [Fin.sum_univ_succ]; simp

/-- the coordinates of z in the basis p, U_0, .., U_3 -/
noncomputable def co (p : EV 5) (U : Fin 4 → EV 5) (z : EV 5) : EV 5 := z ᵥ* (Bm p U)⁻¹

section pt

variable {l1 l2 p : EV 5} {U : Fin 4 → EV 5}

theorem Bm_det (p2 : l2 ⬝ᵥ p = 1) (U2 : ∀ i, l2 ⬝ᵥ U i = 0) (li : LinearIndependent ℝ U) : (Bm p U).det ≠ 0 := fun q => by
  obtain ⟨u, u0, hu⟩ := Matrix.exists_vecMul_eq_zero_iff.2 q
  rw [Bm_mul] at hu
  have h0 : u 0 = 0 := by
    have := congrArg (fun z => l2 ⬝ᵥ z) hu
    simpa [dotProduct_add, dotProduct_sum, dotProduct_smul, p2, U2] using this
  rw [h0, zero_smul, zero_add] at hu
  have := Fintype.linearIndependent_iff.1 li _ hu
  exact u0 (funext fun i => Fin.cases h0 this i)

variable (hB : (Bm p U).det ≠ 0)

include hB

theorem co_exp (z : EV 5) : z = co p U z 0 • p + ∑ i, co p U z (Fin.succ i) • U i := by
  rw [← Bm_mul, co, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hB), Matrix.vecMul_one]

theorem co_bm (u : EV 5) : co p U (u ᵥ* Bm p U) = u := by
  rw [co, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hB), Matrix.vecMul_one]

theorem co_0 (p2 : l2 ⬝ᵥ p = 1) (U2 : ∀ i, l2 ⬝ᵥ U i = 0) (z : EV 5) : co p U z 0 = l2 ⬝ᵥ z := by
  conv_rhs => rw [co_exp hB z]
  simp [dotProduct_add, dotProduct_sum, dotProduct_smul, p2, U2]

theorem co_1 (p1 : l1 ⬝ᵥ p = -1) (z : EV 5) : l1 ⬝ᵥ z = (fun i => l1 ⬝ᵥ U i) ⬝ᵥ Fin.tail (co p U z) - co p U z 0 := by
  conv_lhs => rw [co_exp hB z]
  simp only [dotProduct_add, dotProduct_sum, dotProduct_smul, p1, smul_eq_mul]
  rw [dotProduct]; simp only [Fin.tail, mul_comm]; ring

/-- the coordinates as a linear bijection -/
noncomputable def coE : EV 5 ≃ₗ[ℝ] EV 5 where
  toFun := co p U
  invFun u := u ᵥ* Bm p U
  map_add' a b := by simp [co, Matrix.add_vecMul]
  map_smul' c a := by simp [co, Matrix.smul_vecMul]
  left_inv z := by simp only [co, Matrix.vecMul_vecMul]; rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hB), Matrix.vecMul_one]
  right_inv u := co_bm hB u

variable {V : Type} [Fintype V] {g : V → EV 5} {τ : EV 4} (hτ : ∀ v, co p U (g v) 0 = τ ⬝ᵥ Fin.tail (co p U (g v)))

include hτ

/-- the faces of a list are those of its coordinates -/
theorem co_fc (Z : Set V) : Fc (fun v => Fin.tail (co p U (g v))) Z ↔ Fc g Z := by
  constructor
  · rintro ⟨q, h1, h2⟩
    have e : ∀ v, ((Bm p U)⁻¹ *ᵥ up 0 q) ⬝ᵥ g v = q ⬝ᵥ Fin.tail (co p U (g v)) := fun v => by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec]; show co p U (g v) ⬝ᵥ _ = _
      conv_lhs => rw [← up_eta (co p U (g v))]
      rw [up_dot, mul_zero, zero_add, dotProduct_comm]
    exact ⟨_, fun v hv => (e v).trans (h1 v hv), fun v hv => (h2 v hv).trans_eq (e v).symm⟩
  · rintro ⟨q, h1, h2⟩
    have e : ∀ v, ((q ⬝ᵥ p) • τ + fun i => q ⬝ᵥ U i) ⬝ᵥ Fin.tail (co p U (g v)) = q ⬝ᵥ g v := fun v => by
      conv_rhs => rw [co_exp hB (g v)]
      rw [hτ v]
      simp only [dotProduct_add, dotProduct_sum, dotProduct_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [mul_comm]; congr 1
      rw [dotProduct]; exact Finset.sum_congr rfl fun i _ => by simp only [Fin.tail]; ring
    exact ⟨_, fun v hv => (e v).trans (h1 v hv), fun v hv => (h2 v hv).trans_eq (e v).symm⟩

theorem co_hpoly {L : Set (Set V)} (H : Fac3 L g) : PU6.HPoly fun v => Fin.tail (co p U (g v)) := by
  have fd : ∀ Z, Fc (fun v => Fin.tail (co p U (g v))) Z → ∃ φ : Dual ℝ (EV 4), (∀ v ∈ Z, φ (Fin.tail (co p U (g v))) = 0) ∧ ∀ v, v ∉ Z → 0 < φ (Fin.tail (co p U (g v))) := fun Z ⟨q, h1, h2⟩ => ⟨vd q, h1, h2⟩
  refine ⟨?_, ?_, fun i => ?_⟩
  · let A : EV 5 →ₗ[ℝ] EV 4 := (LinearMap.funLeft ℝ ℝ Fin.succ).comp (coE hB).toLinearMap
    have hA : ∀ z, A z = Fin.tail (co p U z) := fun z => rfl
    have hz : ∀ z ∈ Submodule.span ℝ (Set.range g), co p U z 0 = τ ⬝ᵥ A z := fun z hz => by
      refine Submodule.span_induction (p := fun z _ => (coE hB z) 0 = τ ⬝ᵥ A z) ?_ (by simp) (fun a b _ _ h h' => ?_) (fun c a _ h => ?_) hz
      · rintro _ ⟨v, rfl⟩; exact hτ v
      · rw [map_add, map_add, dotProduct_add, ← h, ← h']; rfl
      · rw [map_smul, map_smul, dotProduct_smul, ← h]; rfl
    have inj : Function.Injective (A.domRestrict (Submodule.span ℝ (Set.range g))) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨z, m⟩ h
      have h : A z = 0 := h
      have h0 := hz z m
      rw [h, dotProduct_zero] at h0
      have : coE hB z = 0 := by
        show co p U z = 0
        rw [← up_eta (co p U z), h0, ← hA, h]; funext i; refine Fin.cases rfl (fun j => rfl) i
      exact Subtype.ext ((coE hB).map_eq_zero_iff.1 this)
    have r := LinearMap.finrank_range_of_inj inj
    rw [H.rk, LinearMap.range_domRestrict, Submodule.map_span, ← Set.range_comp] at r
    exact Submodule.eq_top_of_finrank_eq (by rw [finrank_fin_fun]; exact r)
  · obtain ⟨φ, -, h⟩ := fd ∅ ((co_fc hB hτ _).2 H.pt)
    exact ⟨φ, fun v => h v (Set.notMem_empty v)⟩
  · obtain ⟨φ, h1, h2⟩ := fd {i} ((co_fc hB hτ _).2 (H.vt i))
    exact ⟨φ, h1 i rfl, fun j hj => h2 j hj⟩

end pt

section fam

variable {S : Type} {F : Set (S → ℝ)}

/-- a list in the hyperplane l2 = 0 with the vector p outside: coordinates and facet forms -/
theorem co_fam (hF : FunCls F) {p : S → EV 5} {U : S → Fin 4 → EV 5} (pr : CV F p) (Ur : ∀ i, CV F fun y => U y i) (hB : ∀ y, (Bm (p y) (U y)).det ≠ 0)
    {V : Type} [Fintype V] {L : Set (Set V)} [Fintype (Ft L)] {g : S → V → EV 5} (gr : ∀ v, CV F fun y => g y v) {τ : S → EV 4} (hτ : ∀ y v, co (p y) (U y) (g y v) 0 = τ y ⬝ᵥ Fin.tail (co (p y) (U y) (g y v))) (H : ∀ y, Fac3 L (g y)) :
    ∃ l : S → Ft L → EV 4, Fam F (fun y v => Fin.tail (co (p y) (U y) (g y v))) l fun f v => v ∈ f.1 := by
  have Br : ∀ i j, (fun y => Bm (p y) (U y) i j) ∈ F := fun i j => by
    refine Fin.cases ?_ (fun k => ?_) i
    · exact pr j
    · exact Ur k j
  refine fam_of hF (fun v a => ?_) (fun y => co_hpoly (hB y) (hτ y) (H y)) fun y Z => (co_fc (hB y) (hτ y) Z).trans ((H y).ls Z)
  show (fun y => (g y v) ⬝ᵥ fun i => (Bm (p y) (U y))⁻¹ i a.succ) ∈ F
  refine cls_dot hF (gr v) fun i => ?_
  have : (fun y => (Bm (p y) (U y))⁻¹ i a.succ) = fun y => (Bm (p y) (U y)).det⁻¹ * (Bm (p y) (U y)).adjugate i a.succ := by
    funext y; rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
  rw [this]
  exact hF.mul _ (hF.inv _ (cls_det hF Br) hB) _ (cls_adj hF Br _ _)

end fam

end PT4.Jl
