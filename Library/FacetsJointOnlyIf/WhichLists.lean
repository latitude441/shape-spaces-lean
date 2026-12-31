/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointOnlyIf.Defs
public import Library.TwoFacetsJoint.WhichPairs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The criterion for systems of m facets, example 5, and the positions in W_3.
sysM_iff: "only if": the facet forms. "If": the vectors span R^5, because g i is not in the hyperplane of g j; the sum of the l j is positive; at the vertex v of the facet j take q + N l_j, where q >= 0 on g j and 0 at v only, N large. nullW_s2: z_j = w'/(|w| - w_0) for the first column w = (w_0, w') of A_j; it is injective on rays, so z_2 - z_1 is never 0; its direction is u at the end and constant at the start.   trap5: first lift the second vector to height 1, then shrink u to 0.

Notes on the statements. `Ex5Null` is not proved from `S2id` here: the frame of F_1 in the chart depends on u and must be moved to a constant frame first.

=== STATEMENTS
* sysM_iff : One theorem, `sysM_iff`: for m >= 2 the lists g j over 3-polytopes are pairwise disjoint facets of one 4-polytope, up to one linear bijection of R^5 and positive factors, if and only if there are forms l j that are 0 on the list j and positive on all others.
-/

/-! # Facets joint only if: which lists

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Mf

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf unitInterval

open PT4Fin (Eh hom)

/-- **SYSTEMS ARE GIVEN BY THE POSITION OF THE HYPERPLANES** -/
theorem sysM_iff {J : Type} [Fintype J] (J2 : 2 ≤ Fintype.card J) {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : ∀ j, V j → EV 5} (K : ∀ j, Fac3 (L j) (g j)) : IsSysM g ↔ ∃ l, PosM g l := by
  classical
  constructor
  · rintro ⟨U, _, w, e, hw, ei, dj, hf, T, k, t⟩
    have hx : ∀ u, 0 < (fun _ : U => (1 : ℝ)) u ∧ T (hom w u) = (fun _ : U => (1 : ℝ)) u • T (hom w u) := fun u => ⟨one_pos, (one_smul ℝ _).symm⟩
    choose φ p1 p2 using fun j => (face_x hx _).1 (hf j).1
    have a : ∀ i j v, φ i (T (hom w (e j v))) = k j v * (dv (φ i) ⬝ᵥ g j v) := fun i j v => by rw [(t j v).2, map_smul, dv_dot]; rfl
    refine ⟨fun j => dv (φ j), fun j v => ?_, fun i j ij v => ?_⟩
    · have := p1 j (e j v) ⟨v, rfl⟩
      rw [a] at this; exact (mul_eq_zero.1 this).resolve_left (t j v).1.ne'
    · have := p2 i (e j v) fun ⟨v', q⟩ => dj i j ij v' v q
      rw [a] at this; exact pos_of_mul_pos_right this (t j v).1.le
  · rintro ⟨l, P⟩
    have nV : ∀ j, Nonempty (V j) := fun j => by
      by_contra q; rw [not_nonempty_iff] at q
      have := (K j).rk; rw [Set.range_eq_empty, Submodule.span_empty, finrank_bot] at this; omega
    have oth : ∀ j : J, ∃ i, i ≠ j := fun j => Fintype.exists_ne_of_one_lt_card (by omega) j
    obtain ⟨j1⟩ : Nonempty J := Fintype.card_pos_iff.1 (by omega)
    let x : (Σ j, V j) → EV 5 := fun u => g u.1 u.2
    have ln : ∀ j (u : Σ j, V j), 0 ≤ l j ⬝ᵥ x u := fun j ⟨i, v⟩ => by
      by_cases q : j = i
      · subst q; exact (P.z j v).ge
      · exact (P.p j i q v).le
    have X : PU6.HPoly x := by
      refine ⟨?_, ⟨∑ j, vd (l j), fun ⟨i, v⟩ => ?_⟩, fun ⟨j, v⟩ => ?_⟩
      · by_contra q
        have lt := Submodule.finrank_lt q
        have le : Submodule.span ℝ (Set.range (g j1)) ≤ Submodule.span ℝ (Set.range x) := Submodule.span_mono (by rintro _ ⟨v, rfl⟩; exact ⟨⟨j1, v⟩, rfl⟩)
        have eq := Submodule.eq_of_le_of_finrank_le le (by rw [(K j1).rk]; have : finrank ℝ (EV 5) = 5 := by simp
                                                           omega)
        obtain ⟨i, hi⟩ := oth j1
        obtain ⟨v⟩ := nV i
        have mm : g i v ∈ Submodule.span ℝ (Set.range (g j1)) := by rw [eq]; exact Submodule.subset_span ⟨⟨i, v⟩, rfl⟩
        have : l j1 ⬝ᵥ g i v = 0 := by
          refine Submodule.span_induction (p := fun z _ => l j1 ⬝ᵥ z = 0) ?_ (dotProduct_zero _) (fun a b _ _ h h' => by rw [dotProduct_add, h, h', add_zero]) (fun c a _ h => by rw [dotProduct_smul, h, smul_zero]) mm
          rintro _ ⟨v, rfl⟩; exact P.z j1 v
        exact (P.p j1 i hi.symm v).ne' this
      · rw [LinearMap.sum_apply]
        obtain ⟨i', hi⟩ := oth i
        exact Finset.sum_pos' (fun j _ => ln j ⟨i, v⟩) ⟨i', Finset.mem_univ _, P.p i' i hi v⟩
      · obtain ⟨q, q1, q2⟩ := (K j).vt v
        let N : ℝ := 1 + ∑ u, |q ⬝ᵥ x u| / (l j ⬝ᵥ x u)
        have q0 : q ⬝ᵥ g j v = 0 := q1 v rfl
        refine ⟨vd q + N • vd (l j), ?_, fun ⟨i, v'⟩ ne => ?_⟩
        · show q ⬝ᵥ g j v + N * (l j ⬝ᵥ g j v) = 0; rw [q0, P.z]; ring
        · show 0 < q ⬝ᵥ g i v' + N * (l j ⬝ᵥ g i v')
          by_cases ij : i = j
          · subst ij
            rw [P.z, mul_zero, add_zero]; exact q2 v' fun e => ne (by rw [show v' = v from e])
          · have d0 := P.p j i (Ne.symm ij) v'
            have le : |q ⬝ᵥ g i v'| / (l j ⬝ᵥ g i v') ≤ ∑ u, |q ⬝ᵥ x u| / (l j ⬝ᵥ x u) := Finset.single_le_sum (f := fun u => |q ⬝ᵥ x u| / (l j ⬝ᵥ x u)) (fun u _ => div_nonneg (abs_nonneg _) (ln j u)) (Finset.mem_univ (⟨i, v'⟩ : Σ j, V j))
            rw [div_le_iff₀ d0] at le
            have := neg_abs_le (q ⬝ᵥ g i v')
            have e : N * (l j ⬝ᵥ g i v') = l j ⬝ᵥ g i v' + (∑ u, |q ⬝ᵥ x u| / (l j ⬝ᵥ x u)) * (l j ⬝ᵥ g i v') := by simp only [N]; ring
            rw [e]; linarith
    have : Nonempty (Σ j, V j) := ⟨⟨j1, (nV j1).some⟩⟩
    obtain ⟨T, w, c, hw, c0, hc⟩ := PT4.Fk.pts_of X
    have t : ∀ j v, 0 < c ⟨j, v⟩ ∧ T (hom w ⟨j, v⟩) = c ⟨j, v⟩ • g j v := fun j v => ⟨c0 _, hc _⟩
    refine ⟨_, inferInstance, w, fun j v => ⟨j, v⟩, hw, fun j => sigma_mk_injective, fun i j ij v v' q => ij (congrArg Sigma.fst q), fun j => jf_facet (K j) (t j) ((face_x (fun u => ⟨c0 u, hc u⟩) _).2 ⟨vd (l j), ?_, ?_⟩) ?_, T, fun j v => c ⟨j, v⟩, t⟩
    · rintro _ ⟨v, rfl⟩; exact P.z j v
    · rintro ⟨i, v⟩ q
      exact P.p j i (fun e => q (by subst e; exact ⟨v, rfl⟩)) v
    · intro q
      obtain ⟨i, hi⟩ := oth j
      obtain ⟨v, hv⟩ := Set.eq_univ_iff_forall.1 q ⟨i, (nV i).some⟩
      exact hi (congrArg Sigma.fst hv).symm

end PT4.Mf
