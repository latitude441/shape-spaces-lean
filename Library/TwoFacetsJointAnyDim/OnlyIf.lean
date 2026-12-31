/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJointAnyDim.FlagFrames
public import Library.TwoFacetsJoint.FacetForms

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

The half "only if" of theorem C1, every d = D + 1.
(1) A family of (D+1)-polytopes with one face lattice has continuous facet forms (`fam_of`), so it is a family `CF`. a, b are the two facets.
(2) Take a flag f that ends in a. Its faces f_1 < .. < f_(D+1) = a are a flag t of the facet. As a and b have no common vertex, l_b enters at the place 0, and the frame of f is u_j = bt(f_(j+1)), j < D. Let F_k = mn t_(k+1) - mn t_0, normalized by l_b. Then N_jk = (u_j, F_k) is 0 for k < j and positive for k = j. So N is joined to 1. The same for f' at b: N' = (u'_j, F'_k).
(3) `good_all`: u'_j = sum_i M0_ij u_i modulo l_a, l_b, with M0 null-homotopic. F and F' are zero under l_a, l_b. So (u'_j, F_k) = (M0^T N)_jk. Put M = (M0^T N)^(-1) N'. The vector F'_j - sum_i M_ij F_i is zero under l_a, l_b and all u'_r, a basis of forms, so it is 0. M is a product of null-homotopic maps.
(4) Let g, g' be the given families, and A_y a linear bijection with A(vertex v) = k_v g_v, k_v > 0, for both facets (A_y need not be continuous in y). Continuous forms l1, l2 for g, g' come from sums of determinants (`fc_sum`): l1 = c (l_b o A^(-1)), c > 0; l2 = c' (l_a o A^(-1)). So the frame of g is c^(-1) A(F), that of g' is c'^(-1) A(F'), and the frame map of (g, g') is (c/c') M. The factor r = c/c' is continuous: G' = r P for the first frame vector G' of g' and P = sum_i M_i0 G_i. So the frame map is null-homotopic.
(5) In `RealizedF` the polytopes Q_y are continuous in y, because the model is a homeomorphism; the class of Q_y itself gives A_y.

Notes on the statements. `c1_only` uses of `RealizedF` only: one face lattice, regular on the model, the two facets, their face lists, and the joint class at the point Q_y. The hypotheses `FacD` and `IsSys` of `TheoremC1` stand in the statement and are not used. No compactness. One constant matrix serves all components of S. No cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Two facets joint any dim: only if

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Coo

export PT4.Dma.C1 (Fc)

end PT4.Coo

open Module Matrix unitInterval

set_option linter.unusedSectionVars false

namespace PT4.Coo

open PT4.Dm PT4.Dma.C1 PT4.Ari

open PT4.Fp (Reg)

open PT4.GConv (Vf rk vf_univ face_rk_lt)

open PT4.Au (Fl)

open PT4Fin (Eh hom)

variable {D : ℕ}

variable {S : Type} [TopologicalSpace S]

variable {V Φ : Type} [Fintype V] [Fintype Φ] {x : S → V → EV (D + 2)} {l : S → Φ → EV (D + 2)} {T : Φ → V → Prop}

/-! ## 5. Families of polytopes -/
/-- the linear map with ve p = Jd (1, p) -/
noncomputable def Jd : Eh (D + 1) ≃ₗ[ℝ] EV (D + 2) := Fin.consLinearEquiv ℝ fun _ : Fin (D + 2) => ℝ

theorem jd_ve {U : Type} (w : U → Fin (D + 1) → ℝ) (u : U) : Jd (hom w u) = ve (w u) := rfl

theorem vf_ve {U : Type} [Fintype U] (w : U → Fin (D + 1) → ℝ) (Z : Set U) : Vf (fun u => ve (w u)) Z ↔ PU6.IsFace w Z := by
  rw [PT4.GConv.isFace_vf]
  constructor
  · rintro ⟨φ, a, b⟩; exact ⟨φ.comp Jd.toLinearMap, a, b⟩
  · rintro ⟨φ, a, b⟩
    refine ⟨φ.comp Jd.symm.toLinearMap, fun u hu => ?_, fun u hu => ?_⟩
    · show φ (Jd.symm (ve (w u))) = 0; rw [← jd_ve, Jd.symm_apply_apply]; exact a u hu
    · show 0 < φ (Jd.symm (ve (w u))); rw [← jd_ve, Jd.symm_apply_apply]; exact b u hu

theorem hpoly_ve {U : Type} [Fintype U] {w : U → Fin (D + 1) → ℝ} (hw : PU6.IsPolytope w) : PU6.HPoly fun u => ve (w u) := by
  refine ⟨?_, ?_, fun u => ?_⟩
  · have s := PT4Fin.span_of_affine w hw.1
    rw [eq_top_iff]; rintro z -
    have hz : Jd.symm z ∈ Submodule.span ℝ (Set.range (hom w)) := by rw [show Submodule.span ℝ (Set.range (hom w)) = ⊤ from s]; trivial
    have : Jd (Jd.symm z) ∈ (Submodule.span ℝ (Set.range (hom w))).map (Jd (D := D)).toLinearMap := ⟨_, hz, rfl⟩
    rw [Jd.apply_symm_apply, Submodule.map_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v, rfl⟩
  · exact ⟨LinearMap.proj 0, fun u => by show (0 : ℝ) < ve (w u) 0; exact one_pos⟩
  · obtain ⟨φ, a, b⟩ := (vf_ve w {u}).2 (PT4Fin.face_vertex w hw.2 u)
    exact ⟨φ, a u rfl, fun j hj => b j hj⟩

end PT4.Coo
