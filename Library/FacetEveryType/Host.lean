/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryType.Thin
public import Library.FacetEveryType.Lock
public import Library.FacetEveryType.HostPol
public import Library.FacetEveryType.HostDef
public import Library.FacetGeneric.Family

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

The host for a finite list of stars in the window frame.
The host has the names (vectors of the core) + (V + I). The forms of q0 and of the planes are points inside of the window polygons, so they are > 0 on the whole core. The facet h = 0 has the zeros V, because the vertices span the hyperplane (gen, and an inner point); the plane e has the zeros {f in e} + {e}: a form that is 0 there is a sum of tau and P e, and tau > 0 at the further vector. The lock is `conf_lock`: each cell and each pin is 0 at a vector of the core. Then `served_of`, and `Served.gl` for the affine change that puts the window into the host.

Notes on the statements. The hidden facets are all other facets, with no list of them. No cited theorem, no table.

=== STATEMENTS
* zero_on : a form that is 0 at the vertices of the face J is 0 on its plane
-/

/-! # Facet every type: host

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module Matrix PT4.Arith PT4.Per

open PT4.Cls (VV gv gvec Inc1 PG sv sv_pt T_A T_B T_C)

namespace PT4.Pb

open PT4.Fv (E5)

open PT4.Pa

open PT4.Fk (dv dv_dot vd vd_apply)

open PT4.Fb

theorem span2 (D s t : E5) (h : ∀ y : E5, s ⬝ᵥ y = 0 → t ⬝ᵥ y = 0 → D ⬝ᵥ y = 0) : ∃ a b : ℝ, D = a • s + b • t := by
  have m : vd D ∈ Submodule.span ℝ (Set.range ![vd s, vd t]) := mem_span_of_iInf_ker_le_ker fun y hy => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hy
    exact h y (hy 0) (hy 1)
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union] at m
  obtain ⟨a, b, e⟩ := Submodule.mem_span_pair.1 m
  refine ⟨a, b, ?_⟩
  ext i
  have := LinearMap.congr_fun e (Pi.single i 1)
  simp only [LinearMap.add_apply, LinearMap.smul_apply, vd_apply, dotProduct_single, mul_one] at this
  exact this.symm

theorem span1 (D s : E5) (h : ∀ y : E5, s ⬝ᵥ y = 0 → D ⬝ᵥ y = 0) : ∃ a : ℝ, D = a • s := by
  obtain ⟨a, b, e⟩ := span2 D s s fun y hy _ => h y hy
  exact ⟨a + b, by rw [e, add_smul]⟩

section

variable {I V : Type} [Fintype I] [Fintype V] {P : I → E5} {x : V → E5} {inc : V → I → Prop}

/-- a form that is 0 at the vertices of the face J is 0 on its plane -/
theorem zero_on (gen : ∀ y, tauv ⬝ᵥ y = 0 → (∀ e, 0 ≤ P e ⬝ᵥ y) → ∃ c : V → ℝ, (∀ f, 0 ≤ c f) ∧ y = ∑ f, c f • x f)
    (tab : ∀ e f, 0 ≤ P e ⬝ᵥ x f ∧ (P e ⬝ᵥ x f = 0 ↔ inc f e)) (J : I → Prop) (y0 : E5) (h0 : tauv ⬝ᵥ y0 = 0) (h1 : ∀ e, J e → P e ⬝ᵥ y0 = 0) (h2 : ∀ e, ¬ J e → 0 < P e ⬝ᵥ y0)
    (D : E5) (hD : ∀ f, (∀ e, J e → inc f e) → D ⬝ᵥ x f = 0) (y : E5) (hy : tauv ⬝ᵥ y = 0) (hy' : ∀ e, J e → P e ⬝ᵥ y = 0) : D ⬝ᵥ y = 0 := by
  classical
  have key : ∀ y, tauv ⬝ᵥ y = 0 → (∀ e, 0 ≤ P e ⬝ᵥ y) → (∀ e, J e → P e ⬝ᵥ y = 0) → D ⬝ᵥ y = 0 := by
    intro y a b c
    obtain ⟨l, l0, rfl⟩ := gen y a b
    rw [dotProduct_sum]
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [dotProduct_smul, smul_eq_mul, mul_eq_zero]
    by_cases k : l f = 0
    · exact Or.inl k
    · refine Or.inr (hD f fun e he => (tab e f).2.1 ?_)
      have s := c e he
      rw [dotProduct_sum] at s
      have := (Finset.sum_eq_zero_iff_of_nonneg fun f _ => by rw [dotProduct_smul]; exact mul_nonneg (l0 f) (tab e f).1).1 s f (Finset.mem_univ _)
      rw [dotProduct_smul, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left k
  obtain ⟨s, s0, hs⟩ : ∃ s : ℝ, 0 < s ∧ ∀ e, ¬ J e → 0 ≤ P e ⬝ᵥ (y0 + s • y) := by
    have ev : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ e, ¬ J e → 0 < P e ⬝ᵥ (y0 + s • y) := nhdsWithin_le_nhds (Filter.eventually_all.2 fun e => by
      by_cases k : J e
      · exact Filter.Eventually.of_forall fun s h => absurd k h
      · have cn : Continuous fun s : ℝ => P e ⬝ᵥ (y0 + s • y) := by simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; fun_prop
        exact ((cn.tendsto 0).eventually (lt_mem_nhds (by simpa using h2 e k))).mono fun s h _ => h)
    obtain ⟨s, h, s0⟩ := (ev.and self_mem_nhdsWithin).exists
    exact ⟨s, s0, fun e he => (h e he).le⟩
  have a := key (y0 + s • y) (by rw [dotProduct_add, dotProduct_smul, h0, hy]; simp) (fun e => by
    by_cases k : J e
    · rw [dotProduct_add, dotProduct_smul, h1 e k, hy' e k]; simp
    · exact hs e k) fun e k => by rw [dotProduct_add, dotProduct_smul, h1 e k, hy' e k]; simp
  have b := key y0 h0 (fun e => by by_cases k : J e; exacts [(h1 e k).ge, (h2 e k).le]) h1
  rw [dotProduct_add, dotProduct_smul, b, zero_add, smul_eq_mul, mul_eq_zero] at a
  exact a.resolve_left s0.ne'

end

theorem ratio {n : E5} (h : 0 < n 0) (v : E5) : n ⬝ᵥ v = n 0 * T (n 1 / n 0, n 2 / n 0) (n 3 / n 0, n 4 / n 0) v := by
  rw [dot5]; simp only [T]; field_simp

end PT4.Pb
