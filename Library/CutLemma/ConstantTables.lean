/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.FacetsJointCompact.TableFamily
public import Library.FacetsJointCompact.Chambers

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. This copy does not have the main statement of the argument, because the paper does not use it.

FROM CONES WITH CONSTANT TABLES TO A ONE-TABLE FAN.

A generator is extreme exactly if no other generator has all its zeros; this is read from the constant pattern. Maximal zero sets give the facets. An extreme generator of one cone that is a generator of a second cone is extreme there: take off a small multiple of a generator w' with more zeros; the separating form keeps the difference in the first cone.

=== STATEMENTS
* pol_span : a cone with `Pol` spans the space
-/

/-! # Cut lemma: constant tables

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Ca

export PT4.Jq (InC)

end PT4.Ca

open Finset Module Matrix PT4.Dm PT4.Jc PT4.Jl PT4.Jq

set_option linter.unusedSectionVars false

namespace PT4.Ca

/-- a cone with `Pol` spans the space -/
theorem pol_span {n : ℕ} {V Φ : Type} [Fintype V] [Fintype Φ] {x : V → EV n} {l : Φ → EV n} (P : Pol x l) : Submodule.span ℝ (Set.range x) = ⊤ := by
  by_contra q
  obtain ⟨φ, φ0, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 q) inferInstance
  obtain ⟨u, hu⟩ : ∃ u : EV n, ∀ z, u ⬝ᵥ z = φ z := rep φ
  have ux : ∀ v, u ⬝ᵥ x v = 0 := fun v => by
    rw [hu]
    have : φ (x v) ∈ (Submodule.span ℝ (Set.range x)).map φ := Submodule.mem_map_of_mem (Submodule.subset_span ⟨v, rfl⟩)
    rwa [hφ, Submodule.mem_bot] at this
  have u0 : u ≠ 0 := fun k => φ0 (LinearMap.ext fun z => by rw [← hu, k, zero_dotProduct]; rfl)
  by_cases ne : Nonempty Φ
  · obtain ⟨f⟩ := ne
    obtain ⟨t, ht⟩ := P.kf f u fun v _ => ux v
    obtain ⟨v, hv⟩ := P.nz f
    have := ux v
    rw [ht, smul_dotProduct, smul_eq_mul] at this
    exact u0 (by rw [ht, (mul_eq_zero.1 this).resolve_right hv.ne', zero_smul])
  · rw [not_nonempty_iff] at ne
    obtain ⟨b, -, hb⟩ := P.comp u fun f => ne.elim f
    have : u ⬝ᵥ u = 0 := (congrArg (u ⬝ᵥ ·) hb).trans (by
      show u ⬝ᵥ ∑ i, b i • x i = 0
      rw [dotProduct_sum]; exact Finset.sum_eq_zero fun i _ => by rw [dotProduct_smul, ux, smul_zero])
    exact u0 (dotProduct_self_eq_zero.1 this)

end PT4.Ca
