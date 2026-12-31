/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointOnlyIf.Defs
public import Library.TwoFacetsJoint.WhichPairs
public import Library.TwoFacetsJoint.Shear

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Example 5: three tetrahedra over the 2-sphere; each member is a system.
`sysM_of`: the vertices of all lists span R^5 (two facets do); the sum of the forms is positive on all of them; for a vertex v of the facet j take a form that is 0 at v and positive at the other vertices of the facet j, plus a large multiple of l j. So the lists are the vertices of a 4-polytope, and l j cuts out the facet j. For the example: 4 - t, t, 1 - 2 <u, x> + t are 0 on F_0, F_1, F_2 and positive on the two others, because |<u, q_i>| < 2.

Notes on the statements. `IsSysM`, `PosM` unchanged. No cited theorem.

=== STATEMENTS
* sysM_of, ex_sys, ex_reg : Example 5: three tetrahedra over the 2-sphere; each member is a system.
-/

/-! # Facets joint only if: tetrahedra

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Js

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf unitInterval

open PT4Fin (Eh hom)

theorem sysM_hpoly {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : ∀ j, V j → EV 5} {l : J → EV 5} (K : ∀ j, Fac3 (L j) (g j)) (P : PosM g l) {i0 i1 : J} (h01 : i0 ≠ i1) : PU6.HPoly fun x : (Σ j, V j) => g x.1 x.2 := by
  classical
  have ot : ∀ j, ∃ i, i ≠ j := fun j => by by_cases q : i0 = j; exacts [⟨i1, fun h => h01 (q.trans h.symm)⟩, ⟨i0, q⟩]
  refine ⟨?_, ⟨vd (∑ j, l j), fun x => ?_⟩, fun x => ?_⟩
  · have P2 : Pos2 (g i0) (g i1) (l i1) (l i0) := ⟨P.p _ _ h01.symm, P.z _, P.z _, P.p _ _ h01⟩
    refine eq_top_iff.2 ((sum_hpoly (K i0) (K i1) P2).1.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨v | v, rfl⟩
    exacts [⟨⟨i0, v⟩, rfl⟩, ⟨⟨i1, v⟩, rfl⟩]
  · show 0 < (∑ j, l j) ⬝ᵥ g x.1 x.2
    rw [sum_dotProduct]
    obtain ⟨i, hi⟩ := ot x.1
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, P.p _ _ hi _⟩
    by_cases q : j = x.1
    · subst q; exact (P.z _ _).ge
    · exact (P.p _ _ q _).le
  · obtain ⟨j, v⟩ := x
    obtain ⟨q, q1, q2⟩ := (K j).vt v
    let T : Type := {x : Σ j, V j // x.1 ≠ j}
    obtain ⟨N, hN⟩ : ∃ N : ℝ, ∀ x : T, 0 < q ⬝ᵥ g x.1.1 x.1.2 + N * (l j ⬝ᵥ g x.1.1 x.1.2) := by
      refine ⟨∑ x : T, (|q ⬝ᵥ g x.1.1 x.1.2| + 1) * (l j ⬝ᵥ g x.1.1 x.1.2)⁻¹, fun x => ?_⟩
      have p : ∀ x : T, 0 < l j ⬝ᵥ g x.1.1 x.1.2 := fun x => P.p _ _ x.2.symm _
      have le := Finset.single_le_sum (f := fun x : T => (|q ⬝ᵥ g x.1.1 x.1.2| + 1) * (l j ⬝ᵥ g x.1.1 x.1.2)⁻¹) (fun y _ => mul_nonneg (by positivity) (inv_pos.2 (p y)).le) (Finset.mem_univ x)
      have := mul_le_mul_of_nonneg_right le (p x).le
      simp only [mul_assoc, inv_mul_cancel₀ (p x).ne', mul_one] at this
      have := neg_abs_le (q ⬝ᵥ g x.1.1 x.1.2); linarith
    have val : ∀ x : Σ j, V j, (vd q + N • vd (l j)) (g x.1 x.2) = q ⬝ᵥ g x.1 x.2 + N * (l j ⬝ᵥ g x.1 x.2) := fun x => rfl
    refine ⟨vd q + N • vd (l j), ?_, fun x hx => ?_⟩
    · exact (val ⟨j, v⟩).trans (by rw [q1 v rfl, P.z, mul_zero, add_zero])
    · refine lt_of_lt_of_eq ?_ (val x).symm
      by_cases e : x.1 = j
      · obtain ⟨j', w⟩ := x
        cases e
        show 0 < q ⬝ᵥ g j' w + N * (l j' ⬝ᵥ g j' w)
        rw [P.z, mul_zero, add_zero]; exact q2 w fun h => hx (by rw [Set.mem_singleton_iff.1 h])
      · exact hN ⟨x, e⟩

/-- lists over 3-polytopes in the position `PosM` are pairwise disjoint facets of one 4-polytope -/
theorem sysM_of {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : ∀ j, V j → EV 5} {l : J → EV 5} (K : ∀ j, Fac3 (L j) (g j)) (P : PosM g l) {i0 i1 : J} (h01 : i0 ≠ i1) : IsSysM g := by
  classical
  have hp := sysM_hpoly K P h01
  obtain ⟨v0⟩ := fac_ne' (K i0)
  have : Nonempty (Σ j, V j) := ⟨⟨i0, v0⟩⟩
  obtain ⟨T, w, c, hw, c0, hc⟩ := PT4.Fk.pts_of hp
  have t : ∀ j v, 0 < c ⟨j, v⟩ ∧ T (hom w ⟨j, v⟩) = c ⟨j, v⟩ • g j v := fun j v => ⟨c0 _, hc _⟩
  have ij : ∀ j, Function.Injective fun v : V j => (⟨j, v⟩ : Σ j, V j) := fun j v v' h => by simpa using h
  refine ⟨Σ j, V j, inferInstance, w, fun j v => ⟨j, v⟩, hw, ij, fun i j h v v' q => h (congrArg Sigma.fst q), fun j => ?_, T, fun j v => c ⟨j, v⟩, t⟩
  refine jf_facet (K j) (t j) ((face_x (fun u => ⟨c0 u, hc u⟩) _).2 ⟨vd (l j), ?_, fun u hu => ?_⟩) fun q => ?_
  · rintro _ ⟨v, rfl⟩; exact P.z j v
  · exact P.p _ _ (fun e => hu (by obtain ⟨j', v⟩ := u; cases e; exact ⟨v, rfl⟩)) _
  · obtain ⟨i, hi⟩ : ∃ i, i ≠ j := by by_cases q : i0 = j; exacts [⟨i1, fun h => h01 (q.trans h.symm)⟩, ⟨i0, q⟩]
    obtain ⟨v⟩ := fac_ne' (K i)
    obtain ⟨v', hv⟩ := Set.eq_univ_iff_forall.1 q ⟨i, v⟩
    exact hi (congrArg Sigma.fst hv).symm

/-! ## The family -/
noncomputable abbrev Esp : Finset (MvPolynomial (Fin 3) ℚ) := {MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 - 1}

theorem mem_sp {y : Fin 3 → ℝ} : y ∈ Basic Esp ∅ ↔ y 0 * y 0 + y 1 * y 1 + y 2 * y 2 = 1 := by
  constructor
  · intro h
    have := h.1 _ (Finset.mem_singleton_self _)
    simp [ev] at this; linear_combination this
  · intro h
    refine ⟨fun p hp => ?_, fun p hp => absurd hp (Finset.notMem_empty p)⟩
    rw [Finset.mem_singleton.1 hp]; simp [ev]; linear_combination h

theorem sp_ne : (Basic Esp ∅).Nonempty := ⟨![1, 0, 0], mem_sp.2 (by simp)⟩

/-- the vertices of a tetrahedron with the sum 0 -/
def q4 : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- <u, q_v> -/
def uq (u : Fin 3 → ℝ) (v : Fin 4) : ℝ := u 0 * q4 v 0 + u 1 * q4 v 1 + u 2 * q4 v 2

theorem uq_bd {u : Fin 3 → ℝ} (h : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1) (v : Fin 4) : -2 < uq u v ∧ uq u v < 2 := by
  have : uq u v * uq u v ≤ 3 := by
    fin_cases v <;> simp [uq, q4] <;> nlinarith [mul_self_nonneg (u 0 - u 1), mul_self_nonneg (u 1 - u 2), mul_self_nonneg (u 0 - u 2), mul_self_nonneg (u 0 + u 1), mul_self_nonneg (u 1 + u 2), mul_self_nonneg (u 0 + u 2)]
  constructor <;> nlinarith

/-- the three facets -/
noncomputable def g3 (u : Fin 3 → ℝ) : Fin 3 → Fin 4 → EV 5 :=
  ![fun v => ![1, q4 v 0 / 10, q4 v 1 / 10, q4 v 2 / 10, 4], fun v => ![1, q4 v 0 / 10, q4 v 1 / 10, q4 v 2 / 10, 0], fun v => ![1, u 0 + q4 v 0 / 10, u 1 + q4 v 1 / 10, u 2 + q4 v 2 / 10, 1 + uq u v / 5]]

/-- the three forms 4 - t, t, 1 - 2 <u, x> + t -/
def l3 (u : Fin 3 → ℝ) : Fin 3 → EV 5 := ![![4, 0, 0, 0, -1], ![0, 0, 0, 0, 1], ![1, -2 * u 0, -2 * u 1, -2 * u 2, 1]]

theorem l3_pos {u : Fin 3 → ℝ} (h : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1) : PosM (g3 u) (l3 u) := by
  constructor
  · intro j v
    fin_cases j
    · simp [g3, l3, dotProduct, Fin.sum_univ_five]
    · simp [g3, l3, dotProduct, Fin.sum_univ_five]
    · simp [g3, l3, dotProduct, Fin.sum_univ_five, uq]; linear_combination (-2 : ℝ) * h
  · intro i j hij v
    obtain ⟨b1, b2⟩ := uq_bd h v
    have e : uq u v = u 0 * q4 v 0 + u 1 * q4 v 1 + u 2 * q4 v 2 := rfl
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp [g3, l3, dotProduct, Fin.sum_univ_five]; try linarith)

theorem q4_li {c : Fin 4 → ℝ} (h : ∑ v, c v = 0) (h' : ∀ i, ∑ v, c v * q4 v i = 0) : c = 0 := by
  have h0 := h' 0; have h1 := h' 1; have h2 := h' 2
  simp [Fin.sum_univ_four, q4] at h h0 h1 h2
  funext v; fin_cases v
  · show c 0 = 0; linarith
  · show c 1 = 0; linarith
  · show c 2 = 0; linarith
  · show c 3 = 0; linarith

theorem g3_li (u : Fin 3 → ℝ) (j : Fin 3) : LinearIndependent ℝ (g3 u j) := by
  rw [Fintype.linearIndependent_iff]
  intro c q
  have e : ∀ a, ∑ v, c v * g3 u j v a = 0 := fun a => by simpa [Finset.sum_apply] using congrFun q a
  have s : ∑ v, c v = 0 := by have := e 0; fin_cases j <;> simpa [g3] using this
  refine fun v => congrFun (q4_li s fun i => ?_) v
  have := e i.succ.castSucc
  have s' := s
  simp only [Fin.sum_univ_four] at this s' ⊢
  fin_cases j <;> fin_cases i <;> simp [g3] at this ⊢ <;> first | linarith | linear_combination (10 : ℝ) * this - (10 * u 0) * s' | linear_combination (10 : ℝ) * this - (10 * u 1) * s' | linear_combination (10 : ℝ) * this - (10 * u 2) * s'

theorem g3_fac (u : Fin 3 → ℝ) (j : Fin 3) : Fac3 (Set.univ : Set (Set (Fin 4))) (g3 u j) := fac3_li (g3_li u j)

/-- EACH MEMBER IS A SYSTEM of three pairwise disjoint facets of a 4-polytope -/
theorem ex_sys (y : Basic Esp ∅) : IsSysM (g3 y.1) := sysM_of (g3_fac y.1) (l3_pos (mem_sp.1 y.2)) (i0 := 0) (i1 := 1) (by decide)

theorem ex_reg (j : Fin 3) (v : Fin 4) (a : Fin 5) : Reg Esp ∅ fun y => g3 y.1 j v a := by
  let q : Fin 4 → Fin 3 → ℚ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]
  have cq : ∀ v i, ((q v i : ℚ) : ℝ) = q4 v i := fun v i => by fin_cases v <;> fin_cases i <;> simp [q, q4]
  let p : MvPolynomial (Fin 3) ℚ := (![fun v => ![1, .C (q v 0 / 10), .C (q v 1 / 10), .C (q v 2 / 10), .C 4], fun v => ![1, .C (q v 0 / 10), .C (q v 1 / 10), .C (q v 2 / 10), 0],
    fun v => ![1, .X 0 + .C (q v 0 / 10), .X 1 + .C (q v 1 / 10), .X 2 + .C (q v 2 / 10), 1 + (.X 0 * .C (q v 0) + .X 1 * .C (q v 1) + .X 2 * .C (q v 2)) * .C (1 / 5)]] : Fin 3 → Fin 4 → Fin 5 → MvPolynomial (Fin 3) ℚ) j v a
  refine ⟨p, 1, fun y => ⟨by simp [ev], ?_⟩⟩
  fin_cases j <;> fin_cases a <;> simp [p, g3, ev, uq, MvPolynomial.aeval_C, cq] <;> ring

end PT4.Js
