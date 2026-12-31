/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetK.Conf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

L1, THE MOVING BLOCK. A finite or infinite family of cones x^s in R^5 (s in S), locked by cell forms, stays a type with the classes S after one adds vectors W^s_o that are known from the cell forms and from forms Y^s_j. The vectors W^s and the forms Y^s MOVE WITH THE CLASS s. No numbers occur.
(1) x^s u W^s is in convex position: the sum of the forms (cells and Y^s) that are 0 at a vector is 0 at no other vector, because a second one would be a multiple of the first. (2) The lattices agree by the hypothesis `lat`.
(3) Let w realize the lattice of the member s. The cell forms give facets of w; by `rig` a linear isomorphism Psi carries them to the cell forms of one s'. The index s' is found BEFORE W and Y are used. The vectors x^s'_v are known from the cells, so Psi(w_v) is a positive multiple of x^s'_v. The form of w for the name j is 0 at the v with ZY j v, so it is a positive multiple of Y^s'_j. So Psi(w_o) is 0 at the cells p with ZW p o and at the Y^s'_j with ZO j o, and Psi(w_o) is a positive multiple of W^s'_o. (4) An equivalence of two members restricts to the x^s, so the classes stay different; so s' is the only one.

Notes on the statements. All hypotheses are explicit fields of `Conf`; no field speaks of realizations near one. Z, ZW, ZY, ZO do not depend on s. No cited theorem, no table.

=== STATEMENTS
* Conf, hpoly : Let x^s, s in S, be configurations of vectors in R^5 with linear forms (cells), all with the same table of zeros, such that each realization of the table of the cells is, up to a linear isomorphism and positive factors, one x^s'. Add vectors W^s_o and forms Y^s_j that may CHANGE with s, each known up to a factor from its named zeros, with tables that do not depend on s, and let all the enlarged configurations have the same zero sets of non-negative forms (`Conf`). Then the enlarged configurations are 4-polytopes with one face lattice, no two of them projectively equivalent with names, and every list of points in R^4 with these faces, under any names, is projectively equivalent, with names matched, to exactly one of them (`Conf.classes`).
-/

/-! # Facet generic: conf

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

namespace PT4.Fb

open PT4Fin PT4.Fv PT4.Sm2 PT4.Fk

/-- A FAMILY OF CONES WITH FURTHER VECTORS THAT MOVE WITH THE CLASS -/
structure Conf {S V P O J : Type} (x : S → V → E5) (Ce : S → P → Dual ℝ E5) (W : S → O → E5) (Y : S → J → Dual ℝ E5) (Z : P → V → Prop) (ZW : P → O → Prop) (ZY : J → V → Prop) (ZO : J → O → Prop) : Prop where
  spn : ∀ s, Submodule.span ℝ (Set.range (x s)) = ⊤
  cv : ∀ s p v, 0 ≤ Ce s p (x s v) ∧ (Ce s p (x s v) = 0 ↔ Z p v)
  cw : ∀ s p o, 0 ≤ Ce s p (W s o) ∧ (Ce s p (W s o) = 0 ↔ ZW p o)
  yv : ∀ s j v, 0 ≤ Y s j (x s v) ∧ (Y s j (x s v) = 0 ↔ ZY j v)
  yw : ∀ s j o, 0 ≤ Y s j (W s o) ∧ (Y s j (W s o) = 0 ↔ ZO j o)
  kv : ∀ s v e, (∀ p, Z p v → Ce s p e = 0) → ∃ l : ℝ, e = l • x s v
  ov : ∀ v, ∃ p, ¬ Z p v
  iv : ∀ v v', (∀ p, Z p v → Z p v') → v = v'
  ky : ∀ s j, ∀ H : Dual ℝ E5, (∀ v, ZY j v → H (x s v) = 0) → ∃ l : ℝ, H = l • Y s j
  oy : ∀ j, ∃ v, ¬ ZY j v
  kw : ∀ s o e, (∀ p, ZW p o → Ce s p e = 0) → (∀ j, ZO j o → Y s j e = 0) → ∃ l : ℝ, e = l • W s o
  ow : ∀ o, ∃ p, ¬ ZW p o
  iw : ∀ s o o', ∀ l : ℝ, W s o' = l • W s o → o' = o
  iwv : ∀ s o v, ∀ l : ℝ, W s o ≠ l • x s v
  /-- the lattices agree -/
  lat : ∀ s s', ∀ φ : Dual ℝ E5, (∀ u : V ⊕ O, 0 ≤ φ (Sum.elim (x s) (W s) u)) → ∃ φ' : Dual ℝ E5, (∀ u, 0 ≤ φ' (Sum.elim (x s') (W s') u)) ∧ ∀ u, φ' (Sum.elim (x s') (W s') u) = 0 ↔ φ (Sum.elim (x s) (W s) u) = 0
  /-- the cells determine one member of the family -/
  rig : ∀ (G : V → Eh 4) (F : P → Dual ℝ (Eh 4)), (∀ p v, 0 ≤ F p (G v) ∧ (F p (G v) = 0 ↔ Z p v)) → ∃ (s' : S) (Ψ : Eh 4 ≃ₗ[ℝ] E5), ∀ p, ∃ k : ℝ, 0 < k ∧ ∀ y, F p y = k * Ce s' p (Ψ y)
  dist : ∀ s s', s ≠ s' → ¬ Eqv (x s) (x s')

section

variable {S V P O J : Type} [Fintype V] [Fintype P] [Fintype O] [Fintype J] {x : S → V → E5} {Ce : S → P → Dual ℝ E5} {W : S → O → E5} {Y : S → J → Dual ℝ E5} {Z : P → V → Prop} {ZW : P → O → Prop} {ZY : J → V → Prop} {ZO : J → O → Prop}

theorem Conf.hpoly (A : Conf x Ce W Y Z ZW ZY ZO) (s : S) : PU6.HPoly (Sum.elim (x s) (W s)) := by
  classical
  -- the cells are >= 0
  have nc : ∀ p u, 0 ≤ Ce s p (Sum.elim (x s) (W s) u) := by rintro p (v | o); exacts [(A.cv s p v).1, (A.cw s p o).1]
  have ny : ∀ j u, 0 ≤ Y s j (Sum.elim (x s) (W s) u) := by rintro j (v | o); exacts [(A.yv s j v).1, (A.yw s j o).1]
  have xp : ∀ v, x s v ≠ 0 := fun v e => by
    obtain ⟨p, hp⟩ := A.ov v
    exact hp ((A.cv s p v).2.1 (by rw [e, map_zero]))
  refine ⟨?_, ⟨∑ p, Ce s p, fun u => ?_⟩, fun u => ⟨(∑ p, if Ce s p (Sum.elim (x s) (W s) u) = 0 then Ce s p else 0) + ∑ j, if Y s j (Sum.elim (x s) (W s) u) = 0 then Y s j else 0, ?_, fun u' hu => ?_⟩⟩
  · refine eq_top_iff.2 ((A.spn s).symm.le.trans (Submodule.span_mono ?_))
    rintro _ ⟨v, rfl⟩; exact ⟨.inl v, rfl⟩
  · rw [LinearMap.sum_apply]
    obtain ⟨p, hp⟩ : ∃ p, Ce s p (Sum.elim (x s) (W s) u) ≠ 0 := by
      rcases u with v | o
      · obtain ⟨p, hp⟩ := A.ov v; exact ⟨p, fun e => hp ((A.cv s p v).2.1 e)⟩
      · obtain ⟨p, hp⟩ := A.ow o; exact ⟨p, fun e => hp ((A.cw s p o).2.1 e)⟩
    exact Finset.sum_pos' (fun p _ => nc p u) ⟨p, Finset.mem_univ _, lt_of_le_of_ne (nc p u) hp.symm⟩
  · rw [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro j _; split_ifs with h; exacts [h, rfl]
    · intro p _; split_ifs with h; exacts [h, rfl]
  · rw [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]
    have a1 : ∀ p ∈ Finset.univ, 0 ≤ (if Ce s p (Sum.elim (x s) (W s) u) = 0 then Ce s p else 0) (Sum.elim (x s) (W s) u') := fun p _ => by split_ifs; exacts [nc p u', le_rfl]
    have a2 : ∀ j ∈ Finset.univ, 0 ≤ (if Y s j (Sum.elim (x s) (W s) u) = 0 then Y s j else 0) (Sum.elim (x s) (W s) u') := fun j _ => by split_ifs; exacts [ny j u', le_rfl]
    refine lt_of_le_of_ne (add_nonneg (Finset.sum_nonneg a1) (Finset.sum_nonneg a2)) fun e => hu ?_
    obtain ⟨b1, b2⟩ := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg a1) (Finset.sum_nonneg a2)).1 e.symm
    have c1 : ∀ p, Ce s p (Sum.elim (x s) (W s) u) = 0 → Ce s p (Sum.elim (x s) (W s) u') = 0 := fun p hp => by
      have := (Finset.sum_eq_zero_iff_of_nonneg a1).1 b1 p (Finset.mem_univ _); rwa [ite_eq_left hp] at this
    have c2 : ∀ j, Y s j (Sum.elim (x s) (W s) u) = 0 → Y s j (Sum.elim (x s) (W s) u') = 0 := fun j hj => by
      have := (Finset.sum_eq_zero_iff_of_nonneg a2).1 b2 j (Finset.mem_univ _); rwa [ite_eq_left hj] at this
    rcases u with v | o <;> rcases u' with v' | o'
    · exact congrArg Sum.inl (A.iv v v' fun p hp => (A.cv s p v').2.1 (c1 p ((A.cv s p v).2.2 hp))).symm
    · obtain ⟨l, hl⟩ := A.kv s v (W s o') fun p hp => c1 p ((A.cv s p v).2.2 hp)
      exact (A.iwv s o' v l hl).elim
    · obtain ⟨l, hl⟩ := A.kw s o (x s v') (fun p hp => c1 p ((A.cw s p o).2.2 hp)) fun j hj => c2 j ((A.yw s j o).2.2 hj)
      have l0 : l ≠ 0 := fun h => xp v' (by rw [hl, h, zero_smul])
      exact (A.iwv s o v' l⁻¹ (by rw [hl, smul_smul, inv_mul_cancel₀ l0, one_smul])).elim
    · obtain ⟨l, hl⟩ := A.kw s o (W s o') (fun p hp => c1 p ((A.cw s p o).2.2 hp)) fun j hj => c2 j ((A.yw s j o).2.2 hj)
      exact congrArg Sum.inr (A.iw s o o' l hl)

end

end PT4.Fb
