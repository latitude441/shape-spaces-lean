/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.CutStar
public import Library.NamelessSpaces.ClassHomeo
public import Library.GlueBlocksToChambers.AffineCones

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

ve and fo pass between a linear form on R x R^k and the list of its coefficients. pol_HF: the vectors (1, x_a) are generators of the cone over the polytope, the forms H_F are >= 0 on it with exactly the zeros of the table, each vector at which all of them are >= 0 is a sum of non-negative multiples of the vertex vectors, and each vertex and each facet is determined by its incidences. edge_tab: the smallest face that contains a and b is the intersection of all facets that contain both. So {a, b} is a face exactly if no third vertex is on all these facets. dl_reg and HF_reg: determinants and finite sums and products of regular functions are regular.

=== STATEMENTS
* pol_HF : The vertex vectors of a polytope and the coefficient lists of the forms H_F of its facets are a double description of the cone over the polytope.
* edge_tab : For two vertices a and b of a polytope the set {a, b} is a face if and only if each vertex that is on all facets through a and b is a or b.
* HF_reg : If the coordinates of the vertices are regular functions of y and the vector z(y) has regular coordinates, then the value of H_F for y at z(y) is a regular function of y.
-/

/-! # Nameless spaces: glue data

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PL.N2.Gl

open PT4.Dm (EV Pol)

open PT4.Jc (Edg TopFam)

open PT4.Fp (Reg)

open PT4.Gf (av)

open PT4.Syd (sh)

open PU6 (IsPolytope IsFace IsCombIso)

open PT4Fin (hom Eh IsFacet)

open PT4.Mf (chM hm)

open scoped Classical

/-! ### 1. Forms as vectors -/
/-- the coefficients of a form on `E` -/
noncomputable def ve {k : ℕ} (φ : Dual ℝ (Eh k)) : EV (k + 1) := fun i => φ ((chM k).symm (Pi.single i 1))

theorem ve_dot {k : ℕ} (φ : Dual ℝ (Eh k)) (z : Eh k) : ve φ ⬝ᵥ chM k z = φ z := by
  have h : φ z = (φ ∘ₗ (chM k).symm.toLinearMap) (chM k z) := by simp
  rw [h, LinearMap.pi_apply_eq_sum_univ]
  exact Finset.sum_congr rfl fun i _ => by
    rw [smul_eq_mul, mul_comm]; congr 1
    show φ ((chM k).symm _) = φ ((chM k).symm _)
    congr 2; funext j; simp only [Pi.single_apply, eq_comm]

theorem ve_dot' {k : ℕ} (φ : Dual ℝ (Eh k)) (z : EV (k + 1)) : ve φ ⬝ᵥ z = φ ((chM k).symm z) := by
  rw [← ve_dot, LinearEquiv.apply_symm_apply]

/-- a form with given coefficients -/
noncomputable def fo {k : ℕ} (t : EV (k + 1)) : Dual ℝ (Eh k) := PT4.Du.fr t ∘ₗ (chM k).toLinearMap

theorem fo_ap {k : ℕ} (t : EV (k + 1)) (z : Eh k) : fo t z = t ⬝ᵥ chM k z := rfl

theorem dot_inj {k : ℕ} {t t' : EV (k + 1)} (h : ∀ z, t ⬝ᵥ chM k z = t' ⬝ᵥ chM k z) : t = t' := by
  funext i
  have := h ((chM k).symm (Pi.single i 1))
  rwa [LinearEquiv.apply_symm_apply, dotProduct_single, dotProduct_single, mul_one, mul_one] at this

section

variable {m : ℕ} {V : Type} [Fintype V] {x : V → Fin (m + 1) → ℝ}

theorem pol_HF (hx : IsPolytope x) [Fintype {Z : Set V // IsFacet x Z}] : Pol (hm x) fun F : {Z : Set V // IsFacet x Z} => ve (HF x F.1) := by
  obtain ⟨H, P, tab⟩ := PT4.Mf.pol_aff x hx
  have hv : ∀ (F : {Z : Set V // IsFacet x Z}) i, ve (HF x F.1) ⬝ᵥ hm x i = HF x F.1 (hom x i) := fun F i => ve_dot (HF x F.1) (hom x i)
  have key : ∀ F : {Z : Set V // IsFacet x Z}, ∃ c : ℝ, 0 < c ∧ ve (HF x F.1) = c • H F := fun F => by
    obtain ⟨c, hc⟩ := P.kf F (ve (HF x F.1)) fun i hi => by rw [hv]; exact (HF_form hx F.2).1 i ((tab F i).1 hi)
    obtain ⟨i, hi⟩ := P.nz F
    have h1 : 0 < c * (H F ⬝ᵥ hm x i) := by
      rw [← smul_eq_mul, ← smul_dotProduct, ← hc, hv]
      exact (HF_form hx F.2).2 i fun q => hi.ne' ((tab F i).2 q)
    exact ⟨c, pos_of_mul_pos_left h1 hi.le, hc⟩
  choose c c0 hc using key
  have e : ∀ F y, ve (HF x F.1) ⬝ᵥ y = c F * (H F ⬝ᵥ y) := fun F y => by rw [hc, smul_dotProduct, smul_eq_mul]
  have z : ∀ F y, ve (HF x F.1) ⬝ᵥ y = 0 ↔ H F ⬝ᵥ y = 0 := fun F y => by rw [e, mul_eq_zero, or_iff_right (c0 F).ne']
  refine ⟨fun F i => by rw [e]; exact mul_nonneg (c0 F).le (P.nn F i), P.pos, fun F => ?_, fun i y hy => P.kv i y fun F hF => (z F y).1 (hy F ((z F _).2 hF)), fun F y hy => ?_, P.iv, fun F F' t ht => ?_,
    fun y hy => P.comp y fun F => by have := hy F; rw [e] at this; exact nonneg_of_mul_nonneg_right this (c0 F)⟩
  · obtain ⟨i, hi⟩ := P.nz F; exact ⟨i, by rw [e]; exact mul_pos (c0 F) hi⟩
  · obtain ⟨t, ht⟩ := P.kf F y fun i hi => hy i ((z F _).2 hi)
    exact ⟨t * (c F)⁻¹, by rw [hc, smul_smul, mul_assoc, inv_mul_cancel₀ (c0 F).ne', mul_one, ht]⟩
  · refine P.jf F F' ((c F')⁻¹ * t * c F) ?_
    simp only [hc] at ht
    rw [mul_smul, mul_smul, ← ht, smul_smul, inv_mul_cancel₀ (c0 F').ne', one_smul]

/-- an edge, read from the table -/
theorem edge_tab (hx : IsPolytope x) (a b : V) : IsFace x {a, b} ↔ ∀ u, (∀ Z, IsFacet x Z → a ∈ Z → b ∈ Z → u ∈ Z) → u = a ∨ u = b := by
  constructor
  · intro h u hu
    obtain ⟨f, f0, f1⟩ := (PT4.GConv.isFace_vf _ _).1 h
    by_contra k
    have := ker_face hx h (hom x u) fun Z h1 h2 => (HF_form hx h1).1 u (hu Z h1 (h2 (.inl rfl)) (h2 (.inr rfl)))
    have := PT4Fin.zero_on_span x _ f f0 _ this
    exact (f1 u k).ne' this
  · intro h
    refine (PT4.GConv.isFace_vf _ _).2 ⟨∑ Z : Set V, if IsFacet x Z ∧ a ∈ Z ∧ b ∈ Z then HF x Z else 0, fun u hu => ?_, fun u hu => ?_⟩
    · rw [LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun Z _ => ?_
      split_ifs with q
      · refine (HF_form hx q.1).1 u ?_
        rcases hu with rfl | rfl; exacts [q.2.1, q.2.2]
      · rfl
    · have : ∃ Z, (IsFacet x Z ∧ a ∈ Z ∧ b ∈ Z) ∧ u ∉ Z := by
        by_contra k; push Not at k; exact hu (h u fun Z h1 h2 h3 => k Z ⟨h1, h2, h3⟩)
      obtain ⟨Z, q, hZ⟩ := this
      rw [LinearMap.sum_apply]
      refine Finset.sum_pos' (fun Z _ => ?_) ⟨Z, Finset.mem_univ _, ?_⟩
      · split_ifs with q; exacts [HF_nonneg hx q.1 u, le_rfl]
      · rw [ite_eq_left q]; exact (HF_form hx q.1).2 u hZ

end

section

variable {n : ℕ} {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)}

theorem r0 : Reg E0 H0 fun _ => (0 : ℝ) := by simpa using Reg.const (E := E0) (H := H0) 0

theorem r1 : Reg E0 H0 fun _ => (1 : ℝ) := by simpa using Reg.const (E := E0) (H := H0) 1

theorem dl_reg {m : ℕ} {V : Type} {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} (hX : ∀ a k, Reg E0 H0 fun y => X y a k) (c : Fin (m + 1) → V) {z : Basic E0 H0 → Eh (m + 1)}
    (z1 : Reg E0 H0 fun y => (z y).1) (z2 : ∀ k, Reg E0 H0 fun y => (z y).2 k) : Reg E0 H0 fun y => dl (X y) c (z y) := by
  simp only [dl_apply]
  refine PT4.Fa.Reg.det fun i j => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Mt_last]; exact (z2 j).sub (z1.mul (hX _ j))
  · simp only [Mt_cs]; exact (hX _ j).sub (hX _ j)

theorem HF_reg {m : ℕ} {V : Type} [Fintype V] {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} (hX : ∀ a k, Reg E0 H0 fun y => X y a k) (Z : Set V) {z : Basic E0 H0 → Eh (m + 1)}
    (z1 : Reg E0 H0 fun y => (z y).1) (z2 : ∀ k, Reg E0 H0 fun y => (z y).2 k) : Reg E0 H0 fun y => HF (X y) Z (z y) := by
  simp only [HF, LinearMap.sum_apply]
  refine Reg.sum _ fun k => ?_
  split_ifs with q
  · exact r0
  · simp only [LinearMap.sum_apply]
    refine Reg.sum _ fun c => ?_
    split_ifs with q
    · simp only [LinearMap.smul_apply, smul_eq_mul]
      exact (dl_reg hX c (z := fun y => hom (X y) k) r1 fun j => hX k j).mul (dl_reg hX c z1 z2)
    · exact r0

theorem ve_reg {k : ℕ} {φ : Basic E0 H0 → Dual ℝ (Eh k)} (h : ∀ z : EV (k + 1), (∀ i, ∃ q : ℚ, z i = q) → Reg E0 H0 fun y => φ y ((chM k).symm z)) (i) : Reg E0 H0 fun y => ve (φ y) i :=
  h _ fun j => by by_cases q : j = i; exacts [⟨1, by rw [q, Pi.single_eq_same]; simp⟩, ⟨0, by rw [Pi.single_eq_of_ne q]; simp⟩]

end

end PL.N2.Gl
