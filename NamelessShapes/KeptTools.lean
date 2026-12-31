/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.KeptPolygon
public import NamelessShapes.BasicMaps
public import Library.SymmetryNoMirror.Trivial
public import Library.FacetEveryDimension.Pol
public import Library.FacetFamilyEveryType.Depth
public import Library.Restrict.Lin
public import Library.NamelessSpaces.SetupExists

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Tools for one polygon that the whole group preserves: plane convex polygons, their weights, and a model with regular coordinates

=== HAND PROOF
1. The dual of a polygon. The vectors `(1, F_k)` of a convex polygon and the forms `l_k` of its edges determine each other; a vector that is non-negative on all `l_k` is a sum of the `(1, F_k)` with factors `≥ 0` (`PolyD.comp`): subtract a multiple of the first vertex until an edge form is zero.
2. Three different vertices are linearly independent (`Edg.ne`). 3. Weights: `psi_tr` says how the product of the squares of determinants changes under a projective map with names; so a root of it gives factors that change by one common constant.
4. `FF_tr`: with these weights the polygon can be scaled such that each projective symmetry becomes a linear map that takes `(1, F_k)` to `(1, F'_(σ k))`. 5. `root_basic`: a positive root of a regular function is a basic map. 6. `state_exP`: `S` with a finite list of basic maps has an equivariant model on which all of them are coordinates.

=== FIDELITY
These are steps and no printed statements. They are used in `KeptHub.lean` to `KeptExact.lean`. No published theorem is a hypothesis.
-/

open Module Matrix MvPolynomial

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NamelessShapes.KeptExact
open PT4.Dm (EV)
open PT4.Equi (BasicMap)
open PU6 (IsPolytope IsFace IsCombIso IsProjIso)
open NamelessShapes.KeptPolygon (dact dact_r dact_sr two_ne one_ne third_name IsPolygon)

/-! ## 1. The dual of a convex polygon -/

/-- the vector (1, F k) -/
def fh {n : ℕ} (F : ZMod n → Fin 2 → ℝ) (k : ZMod n) : EV 3 := ![1, F k 0, F k 1]

/-- l k is the form of the edge {k, k + 1} -/
structure PolyD {n : ℕ} (F : ZMod n → Fin 2 → ℝ) (l : ZMod n → EV 3) : Prop where
  nn : ∀ k m, 0 ≤ l k ⬝ᵥ fh F m ∧ (l k ⬝ᵥ fh F m = 0 ↔ m = k ∨ m = k + 1)
  pl : ∀ k z, l k ⬝ᵥ z = 0 → ∃ a b : ℝ, z = a • fh F k + b • fh F (k + 1)

section
variable {n : ℕ} {F : ZMod n → Fin 2 → ℝ} {l : ZMod n → EV 3}

theorem dot3 (a z : EV 3) : a ⬝ᵥ z = a 0 * z 0 + a 1 * z 1 + a 2 * z 2 := by simp [dotProduct, Fin.sum_univ_three]

theorem PolyD.pos (h : PolyD F l) {k m : ZMod n} (a : m ≠ k) (b : m ≠ k + 1) : 0 < l k ⬝ᵥ fh F m :=
  lt_of_le_of_ne (h.nn k m).1 fun e => by rcases (h.nn k m).2.1 e.symm with r | r; exacts [a r, b r]

theorem fh_ne (k : ZMod n) : fh F k ≠ 0 := fun h => by have := congrFun h 0; simp [fh] at this

/-- a vertex is fixed by its two edges -/
theorem PolyD.kv (hn : 3 ≤ n) (h : PolyD F l) (k : ZMod n) (z : EV 3) (h1 : l (k - 1) ⬝ᵥ z = 0) (h2 : l k ⬝ᵥ z = 0) : ∃ c : ℝ, z = c • fh F k := by
  obtain ⟨a, b, rfl⟩ := h.pl k z h2
  have p : 0 < l (k - 1) ⬝ᵥ fh F (k + 1) := h.pos (fun e => two_ne hn (by linear_combination e)) (fun e => one_ne hn (by linear_combination e))
  have z0 := (h.nn (k - 1) k).2.2 (Or.inr (by ring))
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, z0, smul_zero, zero_add, smul_eq_mul] at h1
  exact ⟨a, by rw [(mul_eq_zero.1 h1).resolve_right p.ne', zero_smul, add_zero]⟩

/-- the cone of the polygon -/
theorem PolyD.comp [NeZero n] (hn : 3 ≤ n) (h : PolyD F l) (z : EV 3) (hz : ∀ k, 0 ≤ l k ⬝ᵥ z) : ∃ c : ZMod n → ℝ, (∀ k, 0 ≤ c k) ∧ z = ∑ k, c k • fh F k := by
  classical
  -- a point on an edge form
  have bd : ∀ y : EV 3, (∀ k, 0 ≤ l k ⬝ᵥ y) → ∀ k, l k ⬝ᵥ y = 0 → ∃ c : ZMod n → ℝ, (∀ k, 0 ≤ c k) ∧ y = ∑ k, c k • fh F k := by
    intro y hy k hk
    obtain ⟨a, b, rfl⟩ := h.pl k y hk
    have b0 : 0 ≤ b := by
      have p : 0 < l (k - 1) ⬝ᵥ fh F (k + 1) := h.pos (fun e => two_ne hn (by linear_combination e)) (fun e => one_ne hn (by linear_combination e))
      have := hy (k - 1)
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, (h.nn (k - 1) k).2.2 (Or.inr (by ring)), smul_zero, zero_add, smul_eq_mul] at this
      exact nonneg_of_mul_nonneg_left this p
    have a0 : 0 ≤ a := by
      have p : 0 < l (k + 1) ⬝ᵥ fh F k := h.pos (fun e => one_ne hn (by linear_combination -e)) (fun e => two_ne hn (by linear_combination -e))
      have := hy (k + 1)
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, (h.nn (k + 1) (k + 1)).2.2 (Or.inl rfl), smul_zero, add_zero, smul_eq_mul] at this
      exact nonneg_of_mul_nonneg_left this p
    refine ⟨Pi.single k a + Pi.single (k + 1) b, fun m => add_nonneg (by rw [Pi.single_apply]; split_ifs; exacts [a0, le_rfl]) (by rw [Pi.single_apply]; split_ifs; exacts [b0, le_rfl]), ?_⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  -- go down along the first vertex
  let S := Finset.univ.filter fun k => 0 < l k ⬝ᵥ fh F 0
  have hS : S.Nonempty := ⟨1, by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h.pos (fun e => one_ne hn e.symm) (fun e => two_ne hn (by linear_combination -e))⟩
  obtain ⟨k0, hk0, mn⟩ := S.exists_min_image (fun k => (l k ⬝ᵥ z) / (l k ⬝ᵥ fh F 0)) hS
  have p0 : 0 < l k0 ⬝ᵥ fh F 0 := (Finset.mem_filter.1 hk0).2
  obtain ⟨t, ht⟩ : ∃ t, t = (l k0 ⬝ᵥ z) / (l k0 ⬝ᵥ fh F 0) := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; exact div_nonneg (hz _) p0.le
  have val : ∀ k, l k ⬝ᵥ (z - t • fh F 0) = l k ⬝ᵥ z - t * (l k ⬝ᵥ fh F 0) := fun k => by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  obtain ⟨c, c0, hc⟩ := bd (z - t • fh F 0) (fun k => by
    rw [val]
    by_cases q : 0 < l k ⬝ᵥ fh F 0
    · have := mn k (Finset.mem_filter.2 ⟨Finset.mem_univ _, q⟩)
      rw [← ht, le_div_iff₀ q] at this; linarith
    · rw [le_antisymm (not_lt.1 q) (h.nn k 0).1, mul_zero, sub_zero]; exact hz k) k0 (by rw [val, ht, div_mul_cancel₀ _ p0.ne', sub_self])
  refine ⟨c + Pi.single 0 t, fun k => add_nonneg (c0 k) (by rw [Pi.single_apply]; split_ifs; exacts [t0, le_rfl]), ?_⟩
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, ← hc, Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_add_cancel]
end

/-! ## 2. Flags -/

/-- the vertex k of a flag, the other end of its edge, and the name of its edge -/
def vx {n : ℕ} : DihedralGroup n → ZMod n
  | .r i => i
  | .sr i => -i
def ot {n : ℕ} : DihedralGroup n → ZMod n
  | .r i => i + 1
  | .sr i => -i - 1
def ex {n : ℕ} : DihedralGroup n → ZMod n
  | .r i => i
  | .sr i => -i - 1

/-- the edge and the vertex fix the flag -/
theorem flag_eq {n : ℕ} (hn : 3 ≤ n) {g g' : DihedralGroup n} (h1 : ex g = ex g') (h2 : vx g = vx g') : g = g' := by
  rcases g with i | i <;> rcases g' with j | j
  · exact congrArg _ h1
  · exact absurd h1 (fun e => one_ne hn (by
      have a : i = -j - 1 := h1; have b : i = -j := h2
      linear_combination a - b))
  · exact absurd h1 (fun e => one_ne hn (by
      have a : -i - 1 = j := h1; have b : -i = j := h2
      linear_combination b - a))
  · exact congrArg _ (neg_injective h2)

/-- the image of an edge -/
def de {n : ℕ} : DihedralGroup n → ZMod n → ZMod n
  | .r i, k => k + i
  | .sr i, k => -k - i - 1

theorem vx_mul {n : ℕ} (g g' : DihedralGroup n) : vx (g * g') = dact n g (vx g') := by
  rcases g with i | i <;> rcases g' with j | j
  · rw [DihedralGroup.r_mul_r, dact_r]; exact add_comm _ _
  · rw [DihedralGroup.r_mul_sr, dact_r]; show -(j - i) = -j + i; ring
  · rw [DihedralGroup.sr_mul_r, dact_sr]; show -(i + j) = -j - i; ring
  · rw [DihedralGroup.sr_mul_sr, dact_sr]; show j - i = - -j - i; ring

theorem ex_mul {n : ℕ} (g g' : DihedralGroup n) : ex (g * g') = de g (ex g') := by
  rcases g with i | i <;> rcases g' with j | j
  · rw [DihedralGroup.r_mul_r]; exact add_comm _ _
  · rw [DihedralGroup.r_mul_sr]; show -(j - i) - 1 = -j - 1 + i; ring
  · rw [DihedralGroup.sr_mul_r]; show -(i + j) - 1 = -j - i - 1; ring
  · rw [DihedralGroup.sr_mul_sr]; show j - i = -(-j - 1) - i - 1; ring

section
variable {n : ℕ} [NeZero n] {F : ZMod n → Fin 2 → ℝ} {l : ZMod n → EV 3}

/-- the form of the vertex k: 0 at k, 1 at its neighbours -/
noncomputable def mm (F : ZMod n → Fin 2 → ℝ) (l : ZMod n → EV 3) (k : ZMod n) : EV 3 := (l (k - 1) ⬝ᵥ fh F (k + 1))⁻¹ • l (k - 1) + (l k ⬝ᵥ fh F (k - 1))⁻¹ • l k

theorem mm_dot (k : ZMod n) (z : EV 3) : mm F l k ⬝ᵥ z = (l (k - 1) ⬝ᵥ fh F (k + 1))⁻¹ * (l (k - 1) ⬝ᵥ z) + (l k ⬝ᵥ fh F (k - 1))⁻¹ * (l k ⬝ᵥ z) := by
  rw [mm, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]

variable (hn : 3 ≤ n) (h : PolyD F l)
include hn h

theorem nb_pos (k : ZMod n) : 0 < l (k - 1) ⬝ᵥ fh F (k + 1) ∧ 0 < l k ⬝ᵥ fh F (k - 1) :=
  ⟨h.pos (fun e => two_ne hn (by linear_combination e)) (fun e => one_ne hn (by linear_combination e)), h.pos (fun e => one_ne hn (by linear_combination -e)) (fun e => two_ne hn (by linear_combination -e))⟩

theorem l_zero (k : ZMod n) : l k ⬝ᵥ fh F k = 0 ∧ l k ⬝ᵥ fh F (k + 1) = 0 ∧ l (k - 1) ⬝ᵥ fh F k = 0 :=
  ⟨(h.nn _ _).2.2 (Or.inl rfl), (h.nn _ _).2.2 (Or.inr rfl), (h.nn _ _).2.2 (Or.inr (by ring))⟩

theorem mm_nn (k : ZMod n) {z : EV 3} (hz : ∀ k, 0 ≤ l k ⬝ᵥ z) : 0 ≤ mm F l k ⬝ᵥ z := by
  rw [mm_dot]
  exact add_nonneg (mul_nonneg (inv_pos.2 (nb_pos hn h k).1).le (hz _)) (mul_nonneg (inv_pos.2 (nb_pos hn h k).2).le (hz _))

theorem mm_self (k : ZMod n) : mm F l k ⬝ᵥ fh F k = 0 := by
  rw [mm_dot, (l_zero hn h k).1, (l_zero hn h k).2.2]; ring
theorem mm_succ (k : ZMod n) : mm F l k ⬝ᵥ fh F (k + 1) = 1 := by
  rw [mm_dot, (l_zero hn h k).2.1, inv_mul_cancel₀ (nb_pos hn h k).1.ne']; ring
theorem mm_pred (k : ZMod n) : mm F l k ⬝ᵥ fh F (k - 1) = 1 := by
  rw [mm_dot, (l_zero hn h (k - 1)).1, inv_mul_cancel₀ (nb_pos hn h k).2.ne']; ring

/-- a vector in the frame of three neighbours -/
theorem rep3 (k : ZMod n) (z : EV 3) : z = (z 0 - mm F l k ⬝ᵥ z) • fh F k + ((l (k - 1) ⬝ᵥ fh F (k + 1))⁻¹ * (l (k - 1) ⬝ᵥ z)) • fh F (k + 1) + ((l k ⬝ᵥ fh F (k - 1))⁻¹ * (l k ⬝ᵥ z)) • fh F (k - 1) := by
  obtain ⟨p1, p2⟩ := nb_pos hn h k
  obtain ⟨z1, z2, z3⟩ := l_zero hn h k
  have z4 := (l_zero hn h (k - 1)).1
  obtain ⟨β, hβ⟩ : ∃ β, β = (l (k - 1) ⬝ᵥ fh F (k + 1))⁻¹ * (l (k - 1) ⬝ᵥ z) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = (l k ⬝ᵥ fh F (k - 1))⁻¹ * (l k ⬝ᵥ z) := ⟨_, rfl⟩
  have b1 : β * (l (k - 1) ⬝ᵥ fh F (k + 1)) = l (k - 1) ⬝ᵥ z := by rw [hβ]; field_simp
  have b2 : γ * (l k ⬝ᵥ fh F (k - 1)) = l k ⬝ᵥ z := by rw [hγ]; field_simp
  obtain ⟨c, hc⟩ := h.kv hn k (z - β • fh F (k + 1) - γ • fh F (k - 1)) (by
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, z4, b1]; ring) (by
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, z2, b2]; ring)
  have c0 : z 0 - β * 1 - γ * 1 = c * 1 := congrFun hc 0
  rw [mm_dot, ← hβ, ← hγ, show z 0 - (β + γ) = c by linarith, ← hc]; abel

theorem mm_ge {k j : ZMod n} (hj : j ≠ k) : 1 ≤ mm F l k ⬝ᵥ fh F j := by
  by_contra hc
  push Not at hc
  have a0 : 0 < 1 - mm F l k ⬝ᵥ fh F j := by linarith
  have r := rep3 hn h k (fh F j)
  have f0 : fh F j 0 = 1 := rfl
  rw [f0] at r
  obtain ⟨p1, p2⟩ := nb_pos hn h k
  have b0 := mul_nonneg (inv_pos.2 p1).le (h.nn (k - 1) j).1
  have g0 := mul_nonneg (inv_pos.2 p2).le (h.nn k j).1
  have key : ∀ i, l i ⬝ᵥ fh F j = 0 → l i ⬝ᵥ fh F k = 0 := fun i hi => by
    rw [r] at hi
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hi
    have t1 := mul_nonneg a0.le (h.nn i k).1
    have t2 := mul_nonneg b0 (h.nn i (k + 1)).1
    have t3 := mul_nonneg g0 (h.nn i (k - 1)).1
    exact (mul_eq_zero.1 (by linarith : (1 - mm F l k ⬝ᵥ fh F j) * (l i ⬝ᵥ fh F k) = 0)).resolve_left a0.ne'
  have h1 := (h.nn j k).2.1 (key j (l_zero hn h j).1)
  have h2 := (h.nn (j - 1) k).2.1 (key (j - 1) (l_zero hn h j).2.2)
  rcases h1 with e | e
  · exact hj e.symm
  · rcases h2 with e' | e'
    · exact two_ne hn (by linear_combination e' - e)
    · exact hj (by linear_combination -e')

end

/-! ## 1. Determinants -/

def cr (a b : EV 3) : EV 3 := ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]
def d3 (a b c : EV 3) : ℝ := cr a b ⬝ᵥ c

theorem d3_eq (a b c : EV 3) : d3 a b c = (a 1 * b 2 - a 2 * b 1) * c 0 + (a 2 * b 0 - a 0 * b 2) * c 1 + (a 0 * b 1 - a 1 * b 0) * c 2 := by unfold d3; rw [dot3]; rfl
theorem d3_swap (a b c : EV 3) : d3 b a c = -d3 a b c := by rw [d3_eq, d3_eq]; ring
theorem d3_smul (r s t : ℝ) (a b c : EV 3) : d3 (r • a) (s • b) (t • c) = r * s * t * d3 a b c := by rw [d3_eq, d3_eq]; simp only [Pi.smul_apply, smul_eq_mul]; ring
theorem d3_add (a b c c' : EV 3) : d3 a b (c + c') = d3 a b c + d3 a b c' := dotProduct_add _ _ _
theorem d3_sm (a b c : EV 3) (t : ℝ) : d3 a b (t • c) = t * d3 a b c := by unfold d3; rw [dotProduct_smul, smul_eq_mul]
theorem d3_det (a b c : EV 3) : d3 a b c = (Matrix.of ![a, b, c]).det := by rw [d3_eq, Matrix.det_fin_three]; simp; ring

theorem cramer (a b c z : EV 3) : d3 a b c • z = d3 z b c • a + d3 a z c • b + d3 a b z • c := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, d3_eq]
  fin_cases i <;> simp <;> ring

theorem sum3 (z : EV 3) : z = z 0 • Pi.single 0 1 + z 1 • Pi.single 1 1 + z 2 • Pi.single 2 1 := by
  funext i; fin_cases i <;> simp

theorem d3_map (M : EV 3 ≃ₗ[ℝ] EV 3) : ∃ D : ℝ, D ≠ 0 ∧ ∀ a b c, d3 (M a) (M b) (M c) = D * d3 a b c := by
  have key : ∀ (M : EV 3 ≃ₗ[ℝ] EV 3) a b c, d3 (M a) (M b) (M c) = d3 (M (Pi.single 0 1)) (M (Pi.single 1 1)) (M (Pi.single 2 1)) * d3 a b c := by
    intro M a b c
    have e : ∀ z, M z = z 0 • M (Pi.single 0 1) + z 1 • M (Pi.single 1 1) + z 2 • M (Pi.single 2 1) := fun z => by
      conv_lhs => rw [sum3 z]
      simp only [map_add, map_smul]
    generalize M (Pi.single 0 1) = m0 at *
    generalize M (Pi.single 1 1) = m1 at *
    generalize M (Pi.single 2 1) = m2 at *
    rw [e a, e b, e c]
    simp only [d3_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨_, fun h => ?_, key M⟩
  have h1 := key M (M.symm (Pi.single 0 1)) (M.symm (Pi.single 1 1)) (M.symm (Pi.single 2 1))
  rw [h, zero_mul] at h1
  simp only [LinearEquiv.apply_symm_apply] at h1
  rw [d3_eq] at h1; simp at h1

/-! ## 2. Convex position -/

section
variable {n : ℕ}

/-- each pair k, k+1 is an edge of the cone of the vectors w -/
def Edg (w : ZMod n → EV 3) : Prop := ∀ k, ∃ f : EV 3, ∀ m, 0 ≤ f ⬝ᵥ w m ∧ (f ⬝ᵥ w m = 0 ↔ m = k ∨ m = k + 1)

theorem gon_edg {F : ZMod n → Fin 2 → ℝ} (h : IsPolygon n F) : Edg (fh F) := fun k => by
  obtain ⟨b, a, h1, h2⟩ := h.2 k
  have e : ∀ m, (![b, a 0, a 1] : EV 3) ⬝ᵥ fh F m = b + ∑ i, a i * F m i := fun m => by rw [dot3, Fin.sum_univ_two]; simp [fh]; ring
  exact ⟨![b, a 0, a 1], fun m => ⟨by rw [e]; exact h1 m, by rw [e]; exact (Set.ext_iff.1 h2 m).symm⟩⟩

theorem Edg.map {w w' : ZMod n → EV 3} (h : Edg w) (L : EV 3 ≃ₗ[ℝ] EV 3) {κ : ZMod n → ℝ} (κ0 : ∀ k, 0 < κ k) (hw : ∀ k, w' k = κ k • L (w k)) : Edg w' := fun k => by
  obtain ⟨f, hf⟩ := h k
  refine ⟨PT4.Dm.dv ((PT4.Dm.vd f).comp L.symm.toLinearMap), fun m => ?_⟩
  have e : PT4.Dm.dv ((PT4.Dm.vd f).comp L.symm.toLinearMap) ⬝ᵥ w' m = κ m * (f ⬝ᵥ w m) := by
    rw [PT4.Dm.dv_dot, hw, map_smul]; show κ m * (f ⬝ᵥ L.symm (L (w m))) = _; rw [L.symm_apply_apply]
  rw [e]
  exact ⟨mul_nonneg (κ0 m).le (hf m).1, by rw [mul_eq_zero, or_iff_right (κ0 m).ne']; exact (hf m).2⟩

variable (hn : 3 ≤ n) {w : ZMod n → EV 3} (h : Edg w)
include hn h

/-- a form that is 0 only at one vertex -/
theorem Edg.vert (k : ZMod n) : ∃ f : EV 3, f ⬝ᵥ w k = 0 ∧ ∀ m, m ≠ k → 0 < f ⬝ᵥ w m := by
  obtain ⟨f, hf⟩ := h k; obtain ⟨f', hf'⟩ := h (k - 1)
  refine ⟨f + f', ?_, fun m hm => ?_⟩
  · rw [add_dotProduct, (hf k).2.2 (Or.inl rfl), (hf' k).2.2 (Or.inr (by ring)), add_zero]
  · rw [add_dotProduct]
    refine lt_of_le_of_ne (add_nonneg (hf m).1 (hf' m).1) fun e => ?_
    obtain ⟨e1, e2⟩ := (add_eq_zero_iff_of_nonneg (hf m).1 (hf' m).1).1 e.symm
    have a1 := ((hf m).2.1 e1).resolve_left hm
    rcases (hf' m).2.1 e2 with r | r
    · exact two_ne hn (show (2 : ZMod n) = 0 by linear_combination r - a1)
    · exact hm (by rw [r]; ring)

/-- three different vertices are independent -/
theorem Edg.ne {i j k : ZMod n} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : d3 (w i) (w j) (w k) ≠ 0 := by
  intro h0
  rw [d3_det] at h0
  obtain ⟨v, v0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have rel : ∀ f : EV 3, v 0 * (f ⬝ᵥ w i) + v 1 * (f ⬝ᵥ w j) + v 2 * (f ⬝ᵥ w k) = 0 := fun f => by
    have e : v 0 • w i + v 1 • w j + v 2 • w k = 0 := by
      rw [← hv]; funext a; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    have := congrArg (fun z => f ⬝ᵥ z) e
    simpa [dotProduct_add, dotProduct_smul] using this
  obtain ⟨f1, a1, b1⟩ := h.vert hn i; obtain ⟨f2, a2, b2⟩ := h.vert hn j; obtain ⟨f3, a3, b3⟩ := h.vert hn k
  have r1 := rel f1; have r2 := rel f2; have r3 := rel f3
  rw [a1, mul_zero, zero_add] at r1; rw [a2, mul_zero, add_zero] at r2; rw [a3, mul_zero, add_zero] at r3
  have p1 := b1 j ij.symm; have p2 := b1 k ik.symm; have p3 := b2 i ij; have p4 := b2 k jk.symm; have p5 := b3 i ik; have p6 := b3 j jk
  have s : ∀ {x y a b : ℝ}, x * a + y * b = 0 → 0 < a → 0 < b → (0 < x → y < 0) ∧ (x < 0 → 0 < y) ∧ (x = 0 → y = 0) := fun {x y a b} e ha hb =>
    ⟨fun hx => by by_contra hy; have := mul_pos hx ha; have := mul_nonneg (not_lt.1 hy) hb.le; linarith,
     fun hx => by by_contra hy; have := mul_neg_of_neg_of_pos hx ha; have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hy) hb.le; linarith,
     fun hx => by rw [hx, zero_mul, zero_add] at e; exact (mul_eq_zero.1 e).resolve_right hb.ne'⟩
  have t1 := s r1 p1 p2; have t2 := s r2 p3 p4; have t3 := s r3 p5 p6
  rcases lt_trichotomy (v 0) 0 with q | q | q
  · have := t2.2.1 q; have := t1.1 (t3.2.1 q); linarith
  · refine v0 (funext fun a => ?_)
    fin_cases a
    exacts [q, t3.2.2 q, t2.2.2 q]
  · have := t2.1 q; have := t1.2.1 (t3.1 q); linarith

/-! ## 3. The forms of the edges -/

omit hn h in
/-- the form of the edge k, 1 on the sum of all vertices -/
noncomputable def lE [NeZero n] (w : ZMod n → EV 3) (k : ZMod n) : EV 3 := (d3 (w k) (w (k + 1)) (∑ j, w j))⁻¹ • cr (w k) (w (k + 1))

variable [NeZero n]
omit hn h in
theorem lE_dot (w : ZMod n → EV 3) (k : ZMod n) (z : EV 3) : lE w k ⬝ᵥ z = (d3 (w k) (w (k + 1)) (∑ j, w j))⁻¹ * d3 (w k) (w (k + 1)) z := by
  unfold lE; rw [smul_dotProduct, smul_eq_mul]; rfl

theorem Edg.sum_ne (k : ZMod n) : d3 (w k) (w (k + 1)) (∑ j, w j) ≠ 0 ∧ ∃ f : EV 3, (∀ m, 0 ≤ f ⬝ᵥ w m ∧ (f ⬝ᵥ w m = 0 ↔ m = k ∨ m = k + 1)) ∧ ∀ z, lE w k ⬝ᵥ z = f ⬝ᵥ z := by
  obtain ⟨f, hf⟩ := h k
  have t := third_name hn k
  have c0 : d3 (w k) (w (k + 1)) (w (k + 1 + 1)) ≠ 0 := h.ne hn t.2.2.symm t.1.symm t.2.1.symm
  have f0 : 0 < f ⬝ᵥ w (k + 1 + 1) := lt_of_le_of_ne (hf _).1 fun e => by rcases (hf _).2.1 e.symm with r | r; exacts [t.1 r, t.2.1 r]
  have key : ∀ z, d3 (w k) (w (k + 1)) (w (k + 1 + 1)) * (f ⬝ᵥ z) = d3 (w k) (w (k + 1)) z * (f ⬝ᵥ w (k + 1 + 1)) := fun z => by
    have := congrArg (fun y => f ⬝ᵥ y) (cramer (w k) (w (k + 1)) (w (k + 1 + 1)) z)
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, (hf k).2.2 (Or.inl rfl), (hf (k + 1)).2.2 (Or.inr rfl), mul_zero, zero_add] at this
    exact this
  have fs : 0 < f ⬝ᵥ ∑ j, w j := by
    rw [dotProduct_sum]; exact Finset.sum_pos' (fun j _ => (hf j).1) ⟨_, Finset.mem_univ _, f0⟩
  have s0 : d3 (w k) (w (k + 1)) (∑ j, w j) ≠ 0 := fun e => by
    have := key (∑ j, w j); rw [e, zero_mul] at this
    exact (mul_ne_zero c0 fs.ne') this
  refine ⟨s0, (f ⬝ᵥ ∑ j, w j)⁻¹ • f, fun m => ?_, fun z => ?_⟩
  · rw [smul_dotProduct, smul_eq_mul]
    exact ⟨mul_nonneg (inv_pos.2 fs).le (hf m).1, by rw [mul_eq_zero, or_iff_right (inv_pos.2 fs).ne']; exact (hf m).2⟩
  · rw [lE_dot, smul_dotProduct, smul_eq_mul]
    have a1 := key z; have a2 := key (∑ j, w j)
    have fs' := fs.ne'; have f0' := f0.ne'
    field_simp
    refine mul_right_cancel₀ f0' ?_
    refine mul_left_cancel₀ c0 ?_
    linear_combination (-(d3 (w k) (w (k + 1)) (w (k + 1 + 1)) * (f ⬝ᵥ ∑ j, w j))) * a1 + (d3 (w k) (w (k + 1)) (w (k + 1 + 1)) * (f ⬝ᵥ z)) * a2

theorem Edg.nn (k m : ZMod n) : 0 ≤ lE w k ⬝ᵥ w m ∧ (lE w k ⬝ᵥ w m = 0 ↔ m = k ∨ m = k + 1) := by
  obtain ⟨-, f, hf, e⟩ := h.sum_ne hn k
  rw [e]; exact hf m

omit h in
theorem Edg.pd {F : ZMod n → Fin 2 → ℝ} (h : Edg (fh F)) : PolyD F (lE (fh F)) where
  nn := h.nn hn
  pl k z hz := by
    have t := third_name hn k
    have c0 : d3 (fh F k) (fh F (k + 1)) (fh F (k + 1 + 1)) ≠ 0 := h.ne hn t.2.2.symm t.1.symm t.2.1.symm
    rw [lE_dot, mul_eq_zero, or_iff_right (inv_ne_zero (h.sum_ne hn k).1)] at hz
    have := cramer (fh F k) (fh F (k + 1)) (fh F (k + 1 + 1)) z
    rw [hz, zero_smul, add_zero] at this
    refine ⟨(d3 (fh F k) (fh F (k + 1)) (fh F (k + 1 + 1)))⁻¹ * d3 z (fh F (k + 1)) (fh F (k + 1 + 1)), (d3 (fh F k) (fh F (k + 1)) (fh F (k + 1 + 1)))⁻¹ * d3 (fh F k) z (fh F (k + 1 + 1)), ?_⟩
    rw [mul_smul, mul_smul, ← smul_add, ← this, smul_smul, inv_mul_cancel₀ c0, one_smul]
end

/-! ## 4. The forms under a linear map -/

section
variable {n : ℕ} [NeZero n] {w w' : ZMod n → EV 3} {A : EV 3 ≃ₗ[ℝ] EV 3} {g : DihedralGroup n}

theorem sum_tr (hA : ∀ k, A (w k) = w' (dact n g k)) : A (∑ j, w j) = ∑ j, w' j := by
  rw [map_sum]; simp only [hA]; exact Equiv.sum_comp (dact n g) w'

/-- the two ends of the image of an edge -/
theorem edge_tr (hA : ∀ k, A (w k) = w' (dact n g k)) (k : ZMod n) : ∃ e : ℝ, e * e = 1 ∧ ∀ z, d3 (w' (de g k)) (w' (de g k + 1)) z = e * d3 (A (w k)) (A (w (k + 1))) z := by
  rcases g with i | i
  · refine ⟨1, one_mul 1, fun z => ?_⟩
    rw [hA, hA, dact_r, dact_r, one_mul]
    show d3 (w' (k + i)) (w' (k + i + 1)) z = _
    rw [show k + 1 + i = k + i + 1 by ring]
  · refine ⟨-1, by norm_num, fun z => ?_⟩
    rw [hA, hA, dact_sr, dact_sr]
    show d3 (w' (-k - i - 1)) (w' (-k - i - 1 + 1)) z = _
    rw [show -(k + 1) - i = -k - i - 1 by ring, show -k - i - 1 + 1 = -k - i by ring, d3_swap]; ring

theorem lE_tr (hA : ∀ k, A (w k) = w' (dact n g k)) (k : ZMod n) (z : EV 3) : lE w' (de g k) ⬝ᵥ A z = lE w k ⬝ᵥ z := by
  obtain ⟨D, D0, hD⟩ := d3_map A
  obtain ⟨e, e1, he⟩ := edge_tr hA k
  have e0 : e ≠ 0 := left_ne_zero_of_mul (by rw [e1]; exact one_ne_zero)
  rw [lE_dot, lE_dot, he, he, ← sum_tr hA, hD, hD]
  by_cases q : d3 (w k) (w (k + 1)) (∑ j, w j) = 0
  · rw [q]; simp
  · field_simp

/-- the bijection of the edges -/
def deE (g : DihedralGroup n) : ZMod n ≃ ZMod n := match g with
  | .r i => Equiv.addRight i
  | .sr i => ((Equiv.neg _).trans (Equiv.subRight i)).trans (Equiv.subRight 1)

theorem deE_eq (g : DihedralGroup n) (k) : deE g k = de g k := by rcases g with i | i <;> rfl

/-- the form sigma -/
noncomputable def sv (w : ZMod n → EV 3) : EV 3 := ∑ k, d3 (w k) (w (k + 1)) (∑ j, w j) • cr (w k) (w (k + 1))

theorem sv_dot (w : ZMod n → EV 3) (z : EV 3) : sv w ⬝ᵥ z = ∑ k, d3 (w k) (w (k + 1)) (∑ j, w j) * d3 (w k) (w (k + 1)) z := by
  unfold sv; rw [sum_dotProduct]; exact Finset.sum_congr rfl fun k _ => by rw [smul_dotProduct, smul_eq_mul]; rfl

theorem sv_tr (hA : ∀ k, A (w k) = w' (dact n g k)) : ∃ μ : ℝ, 0 < μ ∧ ∀ z, sv w' ⬝ᵥ A z = μ * (sv w ⬝ᵥ z) := by
  obtain ⟨D, D0, hD⟩ := d3_map A
  refine ⟨D * D, mul_self_pos.2 D0, fun z => ?_⟩
  rw [sv_dot, sv_dot, Finset.mul_sum, ← Equiv.sum_comp (deE g)]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨e, e1, he⟩ := edge_tr hA k
  rw [deE_eq, he, he, ← sum_tr hA, hD, hD]
  linear_combination (D * D * d3 (w k) (w (k + 1)) (∑ j, w j) * d3 (w k) (w (k + 1)) z) * e1

theorem sv_pos (hn : 3 ≤ n) (h : Edg w) (j : ZMod n) : 0 < sv w ⬝ᵥ w j := by
  rw [sv_dot]
  have key : ∀ k, d3 (w k) (w (k + 1)) (∑ j, w j) * d3 (w k) (w (k + 1)) (w j) = d3 (w k) (w (k + 1)) (∑ j, w j) * d3 (w k) (w (k + 1)) (∑ j, w j) * (lE w k ⬝ᵥ w j) := fun k => by
    have := (h.sum_ne hn k).1
    rw [lE_dot]; field_simp
  simp only [key]
  have t := third_name hn j
  refine Finset.sum_pos' (fun k _ => mul_nonneg (mul_self_nonneg _) (h.nn hn k j).1) ⟨j + 1, Finset.mem_univ _, mul_pos (mul_self_pos.2 (h.sum_ne hn _).1) (lt_of_le_of_ne (h.nn hn _ j).1 fun e => ?_)⟩
  rcases (h.nn hn _ j).2.1 e.symm with r | r
  exacts [t.2.2 r.symm, t.1 r.symm]
end

/-! ## 5. The scaled polygon -/

section
variable {n : ℕ} [NeZero n]

noncomputable def Sg (p : ZMod n → Fin 2 → ℝ) (c : ZMod n → ℝ) : EV 3 := sv fun k => c k • fh p k
noncomputable def bc (p : ZMod n → Fin 2 → ℝ) (i : Fin 2) : ℝ := (∑ j, p j i) / n
/-- the scaled polygon -/
noncomputable def FF (p : ZMod n → Fin 2 → ℝ) (c : ZMod n → ℝ) (k : ZMod n) (i : Fin 2) : ℝ := (p k i - bc p i) / (Sg p c ⬝ᵥ fh p k)

noncomputable def LLm (p : ZMod n → Fin 2 → ℝ) (c : ZMod n → ℝ) : EV 3 →ₗ[ℝ] EV 3 where
  toFun z := ![Sg p c ⬝ᵥ z, z 1 - bc p 0 * z 0, z 2 - bc p 1 * z 0]
  map_add' y z := by funext i; fin_cases i <;> simp [dotProduct_add] <;> ring
  map_smul' t z := by funext i; fin_cases i <;> simp [dotProduct_smul] <;> ring

variable (hn : 3 ≤ n) {p p' : ZMod n → Fin 2 → ℝ} {c c' : ZMod n → ℝ} (h : Edg (fh p)) (c0 : ∀ k, 0 < c k)
include hn h c0

theorem Edg.wt : Edg fun k => c k • fh p k := h.map (LinearEquiv.refl ℝ _) c0 fun _ => rfl

theorem Sg_pos (k : ZMod n) : 0 < Sg p c ⬝ᵥ fh p k := by
  have := sv_pos hn (h.wt hn c0) k
  rw [dotProduct_smul, smul_eq_mul] at this
  exact pos_of_mul_pos_right this (c0 k).le

theorem LLm_inj : Function.Injective (LLm p c) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  have h0 : Sg p c ⬝ᵥ z = 0 := congrFun hz 0
  have h1 : z 1 - bc p 0 * z 0 = 0 := congrFun hz 1
  have h2 : z 2 - bc p 1 * z 0 = 0 := congrFun hz 2
  have nn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have e : (n : ℝ) • z = z 0 • ∑ j, fh p j := by
    funext i
    rw [Pi.smul_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, smul_eq_mul]
    fin_cases i
    · show (n : ℝ) * z 0 = z 0 * ∑ j : ZMod n, (1 : ℝ)
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
    · show (n : ℝ) * z 1 = z 0 * ∑ j, p j 0
      have : bc p 0 = (∑ j, p j 0) / n := rfl
      rw [show z 1 = bc p 0 * z 0 by linarith, this]; field_simp
    · show (n : ℝ) * z 2 = z 0 * ∑ j, p j 1
      have : bc p 1 = (∑ j, p j 1) / n := rfl
      rw [show z 2 = bc p 1 * z 0 by linarith, this]; field_simp
  have s : 0 < Sg p c ⬝ᵥ ∑ j, fh p j := by rw [dotProduct_sum]; exact Finset.sum_pos (fun j _ => Sg_pos hn h c0 j) Finset.univ_nonempty
  have z0 : z 0 = 0 := by
    have := congrArg (fun y => Sg p c ⬝ᵥ y) e
    simp only [dotProduct_smul, h0, smul_zero, smul_eq_mul, mul_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_right s.ne'
  rw [z0, zero_smul] at e
  exact (smul_eq_zero.1 e).resolve_left nn

noncomputable def LL : EV 3 ≃ₗ[ℝ] EV 3 := LinearEquiv.ofInjectiveEndo _ (LLm_inj hn h c0)

theorem LL_p (k : ZMod n) : LL hn h c0 (fh p k) = (Sg p c ⬝ᵥ fh p k) • fh (FF p c) k := by
  have s := (Sg_pos hn h c0 k).ne'
  funext i
  show LLm p c (fh p k) i = _
  rw [Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · show Sg p c ⬝ᵥ fh p k = _ * 1; rw [mul_one]
  · show p k 0 - bc p 0 * 1 = _ * ((p k 0 - bc p 0) / _); field_simp
  · show p k 1 - bc p 1 * 1 = _ * ((p k 1 - bc p 1) / _); field_simp

theorem FF_edg : Edg (fh (FF p c)) := h.map (LL hn h c0) (fun k => inv_pos.2 (Sg_pos hn h c0 k)) fun k => by
  rw [LL_p, smul_smul, inv_mul_cancel₀ (Sg_pos hn h c0 k).ne', one_smul]

/-- **THE EXACT LINEAR ACTION** -/
theorem FF_tr (h' : Edg (fh p')) (c0' : ∀ k, 0 < c' k) {g : DihedralGroup n} (M : EV 3 ≃ₗ[ℝ] EV 3) {a : ZMod n → ℝ} {la : ℝ} (l0 : 0 < la)
    (hM : ∀ k, M (fh p k) = a k • fh p' (dact n g k)) (ha : ∀ k, c k * a k = la * c' (dact n g k)) :
    ∃ A : EV 3 ≃ₗ[ℝ] EV 3, ∀ k, A (fh (FF p c) k) = fh (FF p' c') (dact n g k) := by
  let M' : EV 3 ≃ₗ[ℝ] EV 3 := M.trans (LinearEquiv.smulOfNeZero ℝ _ la⁻¹ (inv_ne_zero l0.ne'))
  have hM' : ∀ z, M' z = la⁻¹ • M z := fun z => rfl
  obtain ⟨μ, μ0, hμ⟩ := sv_tr (w := fun k => c k • fh p k) (w' := fun k => c' k • fh p' k) (A := M') (g := g) fun k => by
    rw [hM', map_smul, hM, smul_smul, smul_smul]
    congr 1
    rw [mul_assoc, ha, inv_mul_cancel_left₀ l0.ne']
  have key : ∀ k, a k * (Sg p' c' ⬝ᵥ fh p' (dact n g k)) = la * μ * (Sg p c ⬝ᵥ fh p k) := fun k => by
    have : Sg p' c' ⬝ᵥ (la⁻¹ • M (fh p k)) = μ * (Sg p c ⬝ᵥ fh p k) := hμ (fh p k)
    rw [hM, smul_smul, dotProduct_smul, smul_eq_mul] at this
    have := l0.ne'
    field_simp at *
    linarith
  have t0 : la * μ ≠ 0 := (mul_pos l0 μ0).ne'
  refine ⟨(((LL hn h c0).symm.trans M).trans (LL hn h' c0')).trans (LinearEquiv.smulOfNeZero ℝ _ (la * μ)⁻¹ (inv_ne_zero t0)), fun k => ?_⟩
  have s := (Sg_pos hn h c0 k).ne'
  show (la * μ)⁻¹ • LL hn h' c0' (M ((LL hn h c0).symm (fh (FF p c) k))) = _
  have e1 : (LL hn h c0).symm (fh (FF p c) k) = (Sg p c ⬝ᵥ fh p k)⁻¹ • fh p k := by
    rw [LinearEquiv.symm_apply_eq, map_smul, LL_p, smul_smul, inv_mul_cancel₀ s, one_smul]
  rw [e1, map_smul, hM, map_smul, map_smul, LL_p, smul_smul, smul_smul, smul_smul]
  conv_rhs => rw [← one_smul ℝ (fh (FF p' c') (dact n g k))]
  congr 1
  have := key k
  field_simp
  linarith
end

/-! ## 1. The two forms of R^3 -/

/-- R x R^2 = R^3 -/
def I3 : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] EV 3 where
  toFun q := ![q.1, q.2 0, q.2 1]
  map_add' q q' := by funext i; fin_cases i <;> simp
  map_smul' t q := by funext i; fin_cases i <;> simp
  invFun z := (z 0, ![z 1, z 2])
  left_inv q := Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  right_inv z := by funext i; fin_cases i <;> rfl

theorem I3_p {n : ℕ} (p : ZMod n → Fin 2 → ℝ) (k) : I3 (1, p k) = fh p k := rfl

/-! ## 2. Weights -/

section
variable {n : ℕ} [NeZero n]

noncomputable def psi (p : ZMod n → Fin 2 → ℝ) (k : ZMod n) : ℝ := ∏ l, ∏ x ∈ ({k, l} : Finset (ZMod n))ᶜ.offDiag, d3 (fh p l) (fh p x.1) (fh p x.2) ^ 2 / d3 (fh p k) (fh p x.1) (fh p x.2) ^ 2

theorem mem_od {k l : ZMod n} {x : ZMod n × ZMod n} : x ∈ ({k, l} : Finset (ZMod n))ᶜ.offDiag ↔ (x.1 ≠ k ∧ x.1 ≠ l) ∧ (x.2 ≠ k ∧ x.2 ≠ l) ∧ x.1 ≠ x.2 := by
  simp [Finset.mem_offDiag]

variable (hn : 3 ≤ n) {p p' : ZMod n → Fin 2 → ℝ} (h : Edg (fh p)) (h' : Edg (fh p'))
include hn h

theorem psi_pos (k) : 0 < psi p k := Finset.prod_pos fun l _ => Finset.prod_pos fun x hx => by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := mem_od.1 hx
  exact div_pos (pow_pos_of_ne (h.ne hn a2.symm a4.symm a5)) (pow_pos_of_ne (h.ne hn a1.symm a3.symm a5))
where pow_pos_of_ne {t : ℝ} (ht : t ≠ 0) : 0 < t ^ 2 := by positivity

theorem psi_tr {g : DihedralGroup n} (M : EV 3 ≃ₗ[ℝ] EV 3) {a : ZMod n → ℝ} (a0 : ∀ k, 0 < a k) (hM : ∀ k, M (fh p k) = a k • fh p' (dact n g k)) (k : ZMod n) :
    psi p' (dact n g k) * ((∏ l, a l) ^ 2) ^ ((n - 2) * (n - 3)) = psi p k * a k ^ (2 * (n * ((n - 2) * (n - 3)))) := by
  classical
  obtain ⟨D, D0, hD⟩ := d3_map M
  have rel : ∀ i j l, a i * a j * a l * d3 (fh p' (dact n g i)) (fh p' (dact n g j)) (fh p' (dact n g l)) = D * d3 (fh p i) (fh p j) (fh p l) := fun i j l => by
    rw [← hD, hM, hM, hM, d3_smul]
  let m := (n - 2) * (n - 3)
  have inner : ∀ l, ∏ x ∈ ({dact n g k, dact n g l} : Finset (ZMod n))ᶜ.offDiag, d3 (fh p' (dact n g l)) (fh p' x.1) (fh p' x.2) ^ 2 / d3 (fh p' (dact n g k)) (fh p' x.1) (fh p' x.2) ^ 2 =
      (∏ x ∈ ({k, l} : Finset (ZMod n))ᶜ.offDiag, d3 (fh p l) (fh p x.1) (fh p x.2) ^ 2 / d3 (fh p k) (fh p x.1) (fh p x.2) ^ 2) * (a k ^ 2 / a l ^ 2) ^ m := by
    intro l
    have e1 : ∏ x ∈ ({dact n g k, dact n g l} : Finset (ZMod n))ᶜ.offDiag, d3 (fh p' (dact n g l)) (fh p' x.1) (fh p' x.2) ^ 2 / d3 (fh p' (dact n g k)) (fh p' x.1) (fh p' x.2) ^ 2 =
        ∏ x ∈ ({k, l} : Finset (ZMod n))ᶜ.offDiag, (d3 (fh p l) (fh p x.1) (fh p x.2) ^ 2 / d3 (fh p k) (fh p x.1) (fh p x.2) ^ 2) * (a k ^ 2 / a l ^ 2) := by
      symm
      refine Finset.prod_equiv ((dact n g).prodCongr (dact n g)) (fun x => ?_) fun x hx => ?_
      · rw [mem_od, mem_od]; simp [Equiv.prodCongr_apply]
      · obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := mem_od.1 hx
        have r1 := rel l x.1 x.2; have r2 := rel k x.1 x.2
        have n1 := h.ne hn a1.symm a3.symm a5
        have p1 := (a0 l).ne'; have p2 := (a0 k).ne'; have p3 := (a0 x.1).ne'; have p4 := (a0 x.2).ne'
        show _ = d3 (fh p' (dact n g l)) (fh p' (dact n g x.1)) (fh p' (dact n g x.2)) ^ 2 / d3 (fh p' (dact n g k)) (fh p' (dact n g x.1)) (fh p' (dact n g x.2)) ^ 2
        have q1 : d3 (fh p' (dact n g l)) (fh p' (dact n g x.1)) (fh p' (dact n g x.2)) = D * d3 (fh p l) (fh p x.1) (fh p x.2) / (a l * a x.1 * a x.2) := by rw [← r1]; field_simp
        have q2 : d3 (fh p' (dact n g k)) (fh p' (dact n g x.1)) (fh p' (dact n g x.2)) = D * d3 (fh p k) (fh p x.1) (fh p x.2) / (a k * a x.1 * a x.2) := by rw [← r2]; field_simp
        rw [q1, q2]; field_simp
    rw [e1, Finset.prod_mul_distrib, Finset.prod_const]
    congr 1
    by_cases q : l = k
    · subst q
      rw [div_self (pow_ne_zero 2 (a0 l).ne'), one_pow, one_pow]
    · congr 1
      rw [Finset.offDiag_card, Finset.card_compl, ZMod.card, Finset.card_pair (Ne.symm q)]
      obtain ⟨t, rfl⟩ : ∃ t, n = t + 3 := ⟨n - 3, by omega⟩
      show (t + 1) * (t + 1) - (t + 1) = (t + 1) * t
      rw [Nat.mul_succ, Nat.add_sub_cancel]
  have e2 : psi p' (dact n g k) = psi p k * ∏ l, (a k ^ 2 / a l ^ 2) ^ m := by
    unfold psi
    rw [← Equiv.prod_comp (dact n g), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => inner l
  have p0 : ∏ l, a l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => (a0 l).ne'
  have e3 : ∏ l, (a k ^ 2 / a l ^ 2) ^ m = a k ^ (2 * (n * m)) / ((∏ l, a l) ^ 2) ^ m := by
    rw [Finset.prod_pow, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, ZMod.card, Finset.prod_pow, div_pow]
    congr 1
    rw [← pow_mul, ← pow_mul]
  rw [e2, e3, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ p0))]

omit h in
/-- psi is a regular function of the coordinates of p -/
theorem psi_reg {X : Type} {p : X → ZMod n → Fin 2 → ℝ} (hE : ∀ y, Edg (fh (p y))) (k : ZMod n) : PT4.G.Reg (fun y => fun q : ZMod n × Fin 2 => p y q.1 q.2) fun y => psi (p y) k := by
  have dr : ∀ i j l, PT4.G.Reg (fun y => fun q : ZMod n × Fin 2 => p y q.1 q.2) fun y => d3 (fh (p y) i) (fh (p y) j) (fh (p y) l) := fun i j l => by
    have := PT4.GConv.reg_poly (co := fun y => fun q : ZMod n × Fin 2 => p y q.1 q.2)
      ((MvPolynomial.X (i, 0) * MvPolynomial.X (j, 1) - MvPolynomial.X (i, 1) * MvPolynomial.X (j, 0)) + (MvPolynomial.X (i, 1) - MvPolynomial.X (j, 1)) * MvPolynomial.X (l, 0) + (MvPolynomial.X (j, 0) - MvPolynomial.X (i, 0)) * MvPolynomial.X (l, 1))
    refine (congrArg _ (funext fun y => ?_)).mp this
    simp only [map_add, map_mul, map_sub, MvPolynomial.aeval_X]
    rw [d3_eq]; simp [fh]
  have sq : ∀ {f : X → ℝ}, PT4.G.Reg (fun y => fun q : ZMod n × Fin 2 => p y q.1 q.2) f → PT4.G.Reg (fun y => fun q : ZMod n × Fin 2 => p y q.1 q.2) fun y => f y ^ 2 := fun hf => by
    have := PT4.GConv.reg_mul hf hf; simpa only [sq] using this
  unfold psi
  refine PT4.GConv.reg_prod _ _ fun l => ?_
  have e : (fun y => ∏ x ∈ ({k, l} : Finset (ZMod n))ᶜ.offDiag, d3 (fh (p y) l) (fh (p y) x.1) (fh (p y) x.2) ^ 2 / d3 (fh (p y) k) (fh (p y) x.1) (fh (p y) x.2) ^ 2) =
      fun y => ∏ x : ({k, l} : Finset (ZMod n))ᶜ.offDiag, d3 (fh (p y) l) (fh (p y) x.1.1) (fh (p y) x.1.2) ^ 2 * (d3 (fh (p y) k) (fh (p y) x.1.1) (fh (p y) x.1.2) ^ 2)⁻¹ := by
    funext y; rw [← Finset.prod_coe_sort]; exact Finset.prod_congr rfl fun x _ => div_eq_mul_inv _ _
  rw [e]
  refine PT4.GConv.reg_prod _ _ fun x => PT4.GConv.reg_mul (sq (dr _ _ _)) (PT4.GConv.reg_inv (sq (dr _ _ _)) fun y => pow_ne_zero 2 ?_)
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := mem_od.1 x.2
  exact (hE y).ne hn a1.symm a3.symm a5
end

/-! ## 4. Triangles -/

theorem tri_map {w w' : Fin 3 → EV 3} (h : d3 (w 0) (w 1) (w 2) ≠ 0) (h' : d3 (w' 0) (w' 1) (w' 2) ≠ 0) : ∃ L : EV 3 ≃ₗ[ℝ] EV 3, ∀ k, L (w k) = w' k := by
  have li : ∀ {w : Fin 3 → EV 3}, d3 (w 0) (w 1) (w 2) ≠ 0 → LinearIndependent ℝ w := fun {w} h => by
    rw [d3_det] at h
    have e : (![w 0, w 1, w 2] : Fin 3 → EV 3) = w := by funext i; fin_cases i <;> rfl
    rw [e] at h
    exact Matrix.linearIndependent_rows_of_det_ne_zero h
  let b := basisOfLinearIndependentOfCardEqFinrank (li h) (by simp)
  let b' := basisOfLinearIndependentOfCardEqFinrank (li h') (by simp)
  refine ⟨b.equiv b' (Equiv.refl _), fun k => ?_⟩
  have e1 : b k = w k := by simp [b]
  have e2 : b' k = w' k := by simp [b']
  rw [← e1, ← e2, Basis.equiv_apply]; rfl

/-- one triangle for all states -/
def tri0 : ZMod 3 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![0, 1]]

theorem tri0_d : d3 (fh tri0 0) (fh tri0 1) (fh tri0 2) ≠ 0 := by
  have : d3 (fh tri0 0) (fh tri0 1) (fh tri0 2) = 1 := by
    rw [d3_eq]
    show (0 * 0 - 0 * 1) * 1 + (0 * 1 - 1 * 0) * 0 + ((1 : ℝ) * 1 - 0 * 1) * 1 = 1
    norm_num
  rw [this]; exact one_ne_zero

/-! ## The model -/

section
open PT4.Fp (Reg)
/-- a positive root of a regular function is a basic map -/
theorem root_basic {ν μ J : Type} [Finite J] {S : Set (ν → ℝ)} {P : S → μ → ℝ} (hP : BasicMap P) {ψ : S → J → ℝ} (hr : ∀ j, PT4.G.Reg P fun y => ψ y j) {m : ℕ} (hm : m ≠ 0) {c : S → J → ℝ} (cc : Continuous c)
    (c0 : ∀ y j, 0 < c y j) (hc : ∀ y j, c y j ^ m = ψ y j) : BasicMap (S := S) fun y => (Sum.elim (P y) (c y) : μ ⊕ J → ℝ) := by
  classical
  obtain ⟨Pc, κ, fκ, e, ec, B⟩ := hP
  choose a b hab using hr
  refine ⟨continuous_pi fun i => ?_, κ, fκ, e, ec, ?_⟩
  · rcases i with i | j
    exacts [(continuous_apply i).comp Pc, (continuous_apply j).comp cc]
  let u : ν ⊕ (κ ⊕ μ) → ν ⊕ (κ ⊕ (μ ⊕ J)) := Sum.elim .inl (Sum.elim (fun k => .inr (.inl k)) fun i => .inr (.inr (.inl i)))
  let v : μ → ν ⊕ (κ ⊕ (μ ⊕ J)) := fun i => .inr (.inr (.inl i))
  let z : J → ν ⊕ (κ ⊕ (μ ⊕ J)) := fun j => .inr (.inr (.inr j))
  have b2 : PT4.G.Basic {x : ν ⊕ (κ ⊕ (μ ⊕ J)) → ℝ | ∀ j : J, x ∈ {x : ν ⊕ (κ ⊕ (μ ⊕ J)) → ℝ | x (z j) ^ m * aeval (x ∘ v) (b j) = aeval (x ∘ v) (a j) ∧ 0 < x (z j)}} :=
    PT4.Equi.Basic.iInter fun j => ⟨{X (z j) ^ m * rename v (b j) - rename v (a j)}, {X (z j)}, by
      ext x; simp [aeval_rename, sub_eq_zero]⟩
  have := PT4.Equi.Basic.inter (PT4.Equi.Basic.pull B u) b2
  convert this using 1
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨⟨y, funext fun i => by rcases i with i | i | i <;> rfl⟩, fun j => ⟨?_, c0 y j⟩⟩
    have h : aeval (P y) (b j) ≠ 0 ∧ ψ y j = aeval (P y) (a j) / aeval (P y) (b j) := hab j y
    show c y j ^ m * aeval (P y) (b j) = aeval (P y) (a j)
    rw [hc, h.2, div_mul_cancel₀ _ h.1]
  · rintro ⟨⟨y, hy⟩, h2⟩
    have e1 : ∀ i, x (u i) = (Sum.elim y.1 (Sum.elim (e y) (P y)) : ν ⊕ (κ ⊕ μ) → ℝ) i := fun i => (congrFun hy i).symm
    refine ⟨y, funext fun i => ?_⟩
    rcases i with i | i | i | j
    · exact (e1 (.inl i)).symm
    · exact (e1 (.inr (.inl i))).symm
    · exact (e1 (.inr (.inr i))).symm
    · show c y j = x (z j)
      obtain ⟨h3, h4⟩ := h2 j
      have e2 : x ∘ v = P y := funext fun i => e1 (.inr (.inr i))
      have h : aeval (P y) (b j) ≠ 0 ∧ ψ y j = aeval (P y) (a j) / aeval (P y) (b j) := hab j y
      rw [e2] at h3
      have h5 : x (z j) ^ m = c y j ^ m := by rw [hc, h.2, eq_div_iff h.1]; exact h3
      exact ((pow_left_inj₀ h4.le (c0 y j).le hm).1 h5).symm

section
variable {G ν μ : Type} [Group G] [Finite G] [Finite ν] [Finite μ] {S : Set (ν → ℝ)} [MulAction G S]

/-- **THE MODEL** -/
theorem state_exP (hG : ∀ g : G, BasicMap (S := S) fun y => ((g • y : S) : ν → ℝ)) {P : S → μ → ℝ} (hP : BasicMap P) :
    ∃ (st : Type) (_ : Fintype st) (E0 H0 : Finset (MvPolynomial st ℚ)) (_ : MulAction G (PT4.Ari.Basic E0 H0)) (Ψ : S ≃ₜ PT4.Ari.Basic E0 H0),
      (∀ (g : G) y, Ψ (g • y) = g • Ψ y) ∧ (∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) ∧ ∀ j, Reg E0 H0 fun y => P (Ψ.symm y) j := by
  classical
  choose gc κ' fκ e ec B using hG
  obtain ⟨Pc, κ, fκP, eP, ePc, BP⟩ := hP
  let st : Type := (G × ν) ⊕ ((Σ p : G × G, κ' p.1) ⊕ ((G × κ) ⊕ (G × μ)))
  let F : S → st → ℝ := fun y => Sum.elim (fun p => (p.1 • y : S).1 p.2) (Sum.elim (fun q => e q.1.1 (q.1.2 • y) q.2) (Sum.elim (fun q => eP (q.1 • y) q.2) fun q => P (q.1 • y) q.2))
  let u : ∀ p : G × G, ν ⊕ (κ' p.1 ⊕ ν) → st := fun p => Sum.elim (fun n => .inl (p.2, n)) (Sum.elim (fun k => .inr (.inl ⟨p, k⟩)) fun n => .inl (p.1 * p.2, n))
  let w : G → ν ⊕ (κ ⊕ μ) → st := fun h => Sum.elim (fun n => .inl (h, n)) (Sum.elim (fun k => .inr (.inr (.inl (h, k)))) fun j => .inr (.inr (.inr (h, j))))
  have b1 : PT4.G.Basic {x : st → ℝ | ∀ p : G × G, x ∈ {x : st → ℝ | (fun n => x (u p n)) ∈ Set.range fun y : S => (Sum.elim y.1 (Sum.elim (e p.1 y) (p.1 • y : S).1) : ν ⊕ (κ' p.1 ⊕ ν) → ℝ)}} :=
    PT4.Equi.Basic.iInter fun p => PT4.Equi.Basic.pull (B p.1) (u p)
  have b2 : PT4.G.Basic {x : st → ℝ | ∀ h : G, x ∈ {x : st → ℝ | (fun n => x (w h n)) ∈ Set.range fun y : S => (Sum.elim y.1 (Sum.elim (eP y) (P y)) : ν ⊕ (κ ⊕ μ) → ℝ)}} :=
    PT4.Equi.Basic.iInter fun h => PT4.Equi.Basic.pull BP (w h)
  have Fm : ∀ x : st → ℝ, (∀ p : G × G, (fun n => x (u p n)) ∈ Set.range fun y : S => (Sum.elim y.1 (Sum.elim (e p.1 y) (p.1 • y : S).1) : ν ⊕ (κ' p.1 ⊕ ν) → ℝ)) →
      (∀ h : G, (fun n => x (w h n)) ∈ Set.range fun y : S => (Sum.elim y.1 (Sum.elim (eP y) (P y)) : ν ⊕ (κ ⊕ μ) → ℝ)) →
      ∃ h : (fun n => x (.inl (1, n))) ∈ S, x = F ⟨_, h⟩ := fun x h1 h2 => by
    choose y hy using h1
    choose y' hy' using h2
    have a1 : ∀ p n, (y p).1 n = x (.inl (p.2, n)) := fun p n => congrFun (hy p) (.inl n)
    have a2 : ∀ p k, e p.1 (y p) k = x (.inr (.inl ⟨p, k⟩)) := fun p k => congrFun (hy p) (.inr (.inl k))
    have a3 : ∀ p n, (p.1 • y p : S).1 n = x (.inl (p.1 * p.2, n)) := fun p n => congrFun (hy p) (.inr (.inr n))
    have m : (fun n => x (.inl (1, n))) ∈ S := by
      have : (fun n => x (.inl (1, n))) = (y (1, 1)).1 := funext fun n => (a1 (1, 1) n).symm
      rw [this]; exact (y (1, 1)).2
    refine ⟨m, ?_⟩
    have y1 : ∀ g, y (g, 1) = ⟨_, m⟩ := fun g => Subtype.ext (funext fun n => a1 (g, 1) n)
    have yh : ∀ g h, y (g, h) = h • (⟨_, m⟩ : S) := fun g h => Subtype.ext (funext fun n => by
      rw [← y1 h]
      have h3 : (h • y (h, 1) : S).1 n = x (.inl (h * 1, n)) := a3 (h, 1) n
      rw [h3, mul_one]; exact a1 (g, h) n)
    have yq : ∀ h, y' h = h • (⟨_, m⟩ : S) := fun h => by
      rw [← yh 1 h]; exact Subtype.ext (funext fun n => (congrFun (hy' h) (.inl n)).trans (a1 (1, h) n).symm)
    funext i
    rcases i with ⟨h, n⟩ | ⟨⟨g, h⟩, k⟩ | ⟨h, k⟩ | ⟨h, j⟩
    · show x (.inl (h, n)) = (h • (⟨_, m⟩ : S)).1 n; rw [← yh 1 h]; exact (a1 (1, h) n).symm
    · show _ = e g (h • (⟨_, m⟩ : S)) k; rw [← yh g h]; exact (a2 (g, h) k).symm
    · show _ = eP (h • (⟨_, m⟩ : S)) k; rw [← yq h]; exact (congrFun (hy' h) (.inr (.inl k))).symm
    · show _ = P (h • (⟨_, m⟩ : S)) j; rw [← yq h]; exact (congrFun (hy' h) (.inr (.inr j))).symm
  obtain ⟨E0, H0, hB⟩ := PT4.Equi.Basic.inter b1 b2
  have mem : ∀ x : st → ℝ, x ∈ PT4.Ari.Basic E0 H0 ↔ (∀ p : G × G, (fun n => x (u p n)) ∈ Set.range fun y : S => (Sum.elim y.1 (Sum.elim (e p.1 y) (p.1 • y : S).1) : ν ⊕ (κ' p.1 ⊕ ν) → ℝ)) ∧
      ∀ h : G, (fun n => x (w h n)) ∈ Set.range fun y : S => (Sum.elim y.1 (Sum.elim (eP y) (P y)) : ν ⊕ (κ ⊕ μ) → ℝ) := fun x =>
    (Set.ext_iff.1 hB x).symm
  have FF : ∀ y, F y ∈ PT4.Ari.Basic E0 H0 := fun y => (mem _).2 ⟨fun p => ⟨p.2 • y, funext fun n => by
    rcases n with n | k | n
    · rfl
    · rfl
    · show (p.1 • p.2 • y : S).1 n = ((p.1 * p.2) • y : S).1 n; rw [mul_smul]⟩, fun h => ⟨h • y, funext fun n => by rcases n with n | k | n <;> rfl⟩⟩
  have gs : ∀ h : G, Continuous fun y : S => h • y := fun h => continuous_induced_rng.2 (gc h)
  have Fc : Continuous F := continuous_pi fun i => by
    rcases i with ⟨h, n⟩ | ⟨⟨g, h⟩, k⟩ | ⟨h, k⟩ | ⟨h, j⟩
    · exact (continuous_apply n).comp (gc h)
    · exact (continuous_apply k).comp ((ec g).comp (gs h))
    · exact (continuous_apply k).comp (ePc.comp (gs h))
    · exact (continuous_apply j).comp (Pc.comp (gs h))
  let Ψ : S ≃ₜ PT4.Ari.Basic E0 H0 :=
    { toFun := fun y => ⟨F y, FF y⟩
      invFun := fun x => ⟨fun n => x.1 (.inl (1, n)), (Fm x.1 ((mem _).1 x.2).1 ((mem _).1 x.2).2).choose⟩
      left_inv := fun y => Subtype.ext (funext fun n => by show (1 • y : S).1 n = _; rw [one_smul])
      right_inv := fun x => Subtype.ext (Fm x.1 ((mem _).1 x.2).1 ((mem _).1 x.2).2).choose_spec.symm
      continuous_toFun := Continuous.subtype_mk Fc _
      continuous_invFun := Continuous.subtype_mk (f := fun x : PT4.Ari.Basic E0 H0 => fun n => x.1 (.inl (1, n))) (continuous_pi fun n => (continuous_apply (Sum.inl (1, n) : st)).comp continuous_subtype_val) _ }
  let act : MulAction G (PT4.Ari.Basic E0 H0) :=
    { smul := fun g x => Ψ (g • Ψ.symm x)
      one_smul := fun x => by show Ψ (1 • Ψ.symm x) = x; rw [one_smul, Ψ.apply_symm_apply]
      mul_smul := fun g h x => by show Ψ ((g * h) • Ψ.symm x) = Ψ (g • Ψ.symm (Ψ (h • Ψ.symm x))); rw [Ψ.symm_apply_apply, mul_smul] }
  have fst : Fintype st := Fintype.ofFinite _
  have act_d : ∀ (g : G) (x : PT4.Ari.Basic E0 H0), g • x = Ψ (g • Ψ.symm x) := fun g x => rfl
  have hx : ∀ x : PT4.Ari.Basic E0 H0, F (Ψ.symm x) = x.1 := fun x => congrArg Subtype.val (Ψ.apply_symm_apply x)
  refine ⟨st, fst, E0, H0, act, Ψ, fun g y => by rw [act_d, Ψ.symm_apply_apply], fun g i => ?_, fun j => ?_⟩
  · rcases i with ⟨h, n⟩ | ⟨⟨g', h⟩, k⟩ | ⟨h, k⟩ | ⟨h, j⟩
    · have : (fun x : PT4.Ari.Basic E0 H0 => (g • x).1 (.inl (h, n))) = fun x => x.1 (.inl (h * g, n)) := funext fun x => by
        rw [← hx x]; show (h • g • Ψ.symm x : S).1 n = ((h * g) • Ψ.symm x : S).1 n; rw [mul_smul]
      rw [this]; exact Reg.coord _
    · have : (fun x : PT4.Ari.Basic E0 H0 => (g • x).1 (.inr (.inl ⟨(g', h), k⟩))) = fun x => x.1 (.inr (.inl ⟨(g', h * g), k⟩)) := funext fun x => by
        rw [← hx x]; show e g' (h • g • Ψ.symm x) k = e g' ((h * g) • Ψ.symm x) k; rw [mul_smul]
      rw [this]; exact Reg.coord _
    · have : (fun x : PT4.Ari.Basic E0 H0 => (g • x).1 (.inr (.inr (.inl (h, k))))) = fun x => x.1 (.inr (.inr (.inl (h * g, k)))) := funext fun x => by
        rw [← hx x]; show eP (h • g • Ψ.symm x) k = eP ((h * g) • Ψ.symm x) k; rw [mul_smul]
      rw [this]; exact Reg.coord _
    · have : (fun x : PT4.Ari.Basic E0 H0 => (g • x).1 (.inr (.inr (.inr (h, j))))) = fun x => x.1 (.inr (.inr (.inr (h * g, j)))) := funext fun x => by
        rw [← hx x]; show P (h • g • Ψ.symm x) j = P ((h * g) • Ψ.symm x) j; rw [mul_smul]
      rw [this]; exact Reg.coord _
  · have : (fun x : PT4.Ari.Basic E0 H0 => P (Ψ.symm x) j) = fun x => x.1 (.inr (.inr (.inr (1, j)))) := funext fun x => by
      rw [← hx x]; show _ = P ((1 : G) • Ψ.symm x) j; rw [one_smul]
    rw [this]; exact Reg.coord _
end

end

end NamelessShapes.KeptExact
