/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.CutWeights

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

The truncated polytope at one point y, part 2: the double description.
Let z be an extreme ray of the cone {N >= 0}. It is in the cone of X_y: z = sum zeta_w x_w. If only marked zeta_w are not 0, z is a sum of marked vertices. Else let zeta_q > 0, q not marked. By the weights at most one N_q' and at most one N_e is 0 at z. Let s be the closed set of z (the vertices on all facets F with N_F(z) = 0). If no N_F is 0, or s has four vertices, one of them not marked, there are four independent vectors that are 0 at these N_F, and two more linear conditions leave dimension 2: z is not extreme. If s = {q}, N_q(z) < 0. If s = {q, v}, N_s(z) < 0. If s has three vertices, one N_q' and one N_e are 0 at z, and the weights give s = {q', v', b'}, e = {q', v'}. So all forms that are 0 at z are 0 at u_s, and z is a multiple of u_s.

Notes on the statements. No cited theorem.

=== STATEMENTS
* nok : n independent vectors and at most n - 2 linear conditions leave more than one ray
* li3 : The closed triple as a set of three distinct vertices
-/

/-! # Two polygons joint: cut polytope

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jc

open PT4.Dm PT4.Fp

variable {M W Φ : Type}

/-- n independent vectors and at most n - 2 linear conditions leave more than one ray -/
theorem nok {n k : ℕ} (h : k + 2 ≤ n) {v : Fin n → EV 5} (li : LinearIndependent ℝ v) (a : Fin k → EV 5) {z : EV 5} (H : ∀ d ∈ Submodule.span ℝ (Set.range v), (∀ i, a i ⬝ᵥ d = 0) → ∃ c : ℝ, d = c • z) : False := by
  set S := Submodule.span ℝ (Set.range v)
  have dS : finrank ℝ S = n := by rw [finrank_span_eq_card li, Fintype.card_fin]
  let A : S →ₗ[ℝ] (Fin k → ℝ) := (Matrix.of a).mulVecLin.comp S.subtype
  have r := A.finrank_range_add_finrank_ker
  have r1 := (LinearMap.range A).finrank_le
  rw [finrank_fin_fun] at r1
  rw [dS] at r
  have le : (LinearMap.ker A).map S.subtype ≤ Submodule.span ℝ {z} := by
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨c, hc⟩ := H d.1 d.2 fun i => congrFun (LinearMap.mem_ker.1 hd) i
    show d.1 ∈ _
    rw [hc]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z)
  have r2 := (Submodule.finrank_mono le).trans (finrank_span_le_card ({z} : Set (EV 5)))
  rw [Submodule.finrank_map_subtype_eq] at r2
  simp only [Set.toFinset_singleton, Finset.card_singleton] at r2
  omega

theorem spn0 {ι : Type} {v : ι → EV 5} {y : EV 5} (h : ∀ i, y ⬝ᵥ v i = 0) {d : EV 5} (hd : d ∈ Submodule.span ℝ (Set.range v)) : y ⬝ᵥ d = 0 := by
  induction hd using Submodule.span_induction with
  | mem d hd => obtain ⟨i, rfl⟩ := hd; exact h i
  | zero => exact dotProduct_zero _
  | add a b _ _ h1 h2 => rw [dotProduct_add, h1, h2, add_zero]
  | smul r a _ h => rw [dotProduct_smul, h, smul_zero]

section

variable [Fintype M] [Fintype W] [Fintype Φ] {x : M ⊕ W → EV 5} {l : Φ → EV 5} {Z : Φ → M ⊕ W → Prop}

instance : Finite (EE Z) := Subtype.finite

noncomputable instance : Fintype (EE Z) := Fintype.ofFinite _

/-- the closed triple as a set of three distinct vertices -/
theorem li3 (P : Pol x l) {a b c : M ⊕ W} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : LinearIndependent ℝ ![x a, x b, x c] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  obtain ⟨r, s, t⟩ := ind3 P h1 h2 h3 (r := g 0) (s := g 1) (t := g 2) hg
  intro i; fin_cases i; exacts [r, s, t]

end

end PT4.Jc
