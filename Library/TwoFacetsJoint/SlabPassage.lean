/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.Coordinates

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Two bodies in two hyperplanes of R^5 are the ends of a slab.
p = g'_a'/l2(g'_a') - g_a/l1(g_a) has l2(p) = 1, l1(p) = -1. U = (g_a, g_b, g_c, g_d) is a basis of l2 = 0 by `slab_corner`, used at one point with the class of all functions. With h_i = l1(U_i): h(x) = l1(g) > 0 and h(x') = l2(g') > 0. A normalized difference g_b/l1(g_b) - g_a/l1(g_a) has first coordinate 0 and its last four coordinates are the difference of the corner frame of x; so the frame equation in R^5 becomes the hypothesis of `slab_frame`.

Notes on the statements. The frames do not depend on p. l1, l2 are defined up to positive functions; the frames then change by a positive factor. No cited theorem.

=== STATEMENTS
* crn_li, pair_slab : Two bodies in two hyperplanes of R^5 are the ends of a slab.
-/

/-! # Two facets joint: slab passage

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Jl

open PT4.Dm PT4.Jc PT4.Fdm

/-- the last four coordinates, as a linear map -/
noncomputable def tl (p : EV 5) (U : Fin 4 → EV 5) : EV 5 →ₗ[ℝ] EV 4 where
  toFun z := Fin.tail (co p U z)
  map_add' a b := by simp only [co, Matrix.add_vecMul]; rfl
  map_smul' c a := by simp only [co, Matrix.smul_vecMul]; rfl

section pt

variable {V : Type} [Fintype V] {L : Set (Set V)} {g : V → EV 5}

theorem crn_li (H : Fac3 L g) {l1 l2 p : EV 5} (a1 : ∀ v, 0 < l1 ⬝ᵥ g v) (a2 : ∀ v, l2 ⬝ᵥ g v = 0) (p1 : l1 ⬝ᵥ p = -1) (p2 : l2 ⬝ᵥ p = 1) {a b c d : V} {A B : Ft L} (C : Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B) :
    LinearIndependent ℝ ![g a, g b, g c, g d] := by
  classical
  let _ : Fintype (Ft L) := Fintype.ofFinite _
  let bs := finBasisOfFinrankEq ℝ (Submodule.span ℝ (Set.range g)) H.rk
  let U : Fin 4 → EV 5 := fun i => (bs i : EV 5)
  have li : LinearIndependent ℝ U := bs.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  have U2 : ∀ i, l2 ⬝ᵥ U i = 0 := fun i => by
    refine Submodule.span_induction (p := fun z _ => l2 ⬝ᵥ z = 0) ?_ (dotProduct_zero _) (fun a b _ _ h h' => by rw [dotProduct_add, h, h', add_zero]) (fun c a _ h => by rw [dotProduct_smul, h, smul_zero]) (bs i).2
    rintro _ ⟨v, rfl⟩; exact a2 v
  have hB := Bm_det p2 U2 li
  have z0 : ∀ v, co p U (g v) 0 = 0 := fun v => (co_0 hB p2 U2 _).trans (a2 v)
  have hF := univ_cls Unit
  obtain ⟨l, Q⟩ := co_fam hF (S := Unit) (p := fun _ => p) (U := fun _ => U) (fun _ => trivial) (fun _ _ => trivial) (fun _ => hB) (g := fun _ => g) (fun _ _ => trivial) (τ := fun _ => 0) (fun _ v => by rw [zero_dotProduct]; exact z0 v) fun _ => H
  have h0 : ∀ (_ : Unit) v, 0 < (fun i => l1 ⬝ᵥ U i) ⬝ᵥ Fin.tail (co p U (g v)) := fun _ v => by
    have := co_1 hB p1 (g v); rw [z0, sub_zero] at this; rw [← this]; exact a1 v
  have G := (slab_corner hF (h := fun _ => fun i => l1 ⬝ᵥ U i) (fun _ => trivial) Q h0 C).1.det ()
  have := Matrix.linearIndependent_rows_of_det_ne_zero G
  refine LinearIndependent.of_comp (tl p U) ?_
  convert this using 1
  funext i; fin_cases i <;> rfl

end pt

variable {S : Type} {F : Set (S → ℝ)}

/-- the passage from (g, g') in R^5 to (h, x, x') -/
theorem pair_slab (hF : FunCls F) {V V' : Type} [Fintype V] [Fintype V'] {L : Set (Set V)} {L' : Set (Set V')} {g : S → V → EV 5} {g' : S → V' → EV 5}
    (gr : ∀ v, CV F fun y => g y v) (gr' : ∀ v, CV F fun y => g' y v) (H : ∀ y, Fac3 L (g y)) (H' : ∀ y, Fac3 L' (g' y)) (st : StepFr F L L' g g') :
    ∃ (p : S → EV 5) (U : S → Fin 4 → EV 5) (h : S → EV 4), (∀ y, (Bm (p y) (U y)).det ≠ 0) ∧ (∀ y v, co (p y) (U y) (g y v) 0 = 0) ∧ (∀ y v, co (p y) (U y) (g' y v) 0 = h y ⬝ᵥ tl (p y) (U y) (g' y v)) ∧
      Slab F h (fun y v => tl (p y) (U y) (g y v)) fun y v => tl (p y) (U y) (g' y v) := by
  classical
  let _ : Fintype (Ft L) := Fintype.ofFinite _
  let _ : Fintype (Ft L') := Fintype.ofFinite _
  obtain ⟨l1, l2, a, b, c, d, A, B, a', b', c', d', A', B', M, r1, r2, ps, C, C', hM, e⟩ := st
  have i1 : ∀ y v, l1 y ⬝ᵥ nr (l1 y) (g y) v = 1 := fun y v => by unfold nr; rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ ((ps y).a1 v).ne']
  have i2 : ∀ y v, l2 y ⬝ᵥ nr (l1 y) (g y) v = 0 := fun y v => by unfold nr; rw [dotProduct_smul, (ps y).a2, smul_zero]
  have i3 : ∀ y v, l1 y ⬝ᵥ nr (l2 y) (g' y) v = 0 := fun y v => by unfold nr; rw [dotProduct_smul, (ps y).b1, smul_zero]
  have i4 : ∀ y v, l2 y ⬝ᵥ nr (l2 y) (g' y) v = 1 := fun y v => by unfold nr; rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ ((ps y).b2 v).ne']
  let p : S → EV 5 := fun y => nr (l2 y) (g' y) a' - nr (l1 y) (g y) a
  let U : S → Fin 4 → EV 5 := fun y => ![g y a, g y b, g y c, g y d]
  have p1 : ∀ y, l1 y ⬝ᵥ p y = -1 := fun y => by simp only [p]; rw [dotProduct_sub, i1, i3, zero_sub]
  have p2 : ∀ y, l2 y ⬝ᵥ p y = 1 := fun y => by simp only [p]; rw [dotProduct_sub, i2, i4, sub_zero]
  have U2 : ∀ y i, l2 y ⬝ᵥ U y i = 0 := fun y i => by fin_cases i <;> exact (ps y).a2 _
  have hB : ∀ y, (Bm (p y) (U y)).det ≠ 0 := fun y => Bm_det (p2 y) (U2 y) (crn_li (H y) (ps y).a1 (ps y).a2 (p1 y) (p2 y) C)
  have pr : CV F p := CV.sub hF (CV.smul hF (hF.inv _ (CV.dot hF r2 (gr' a')) fun y => ((ps y).b2 a').ne') (gr' a')) (CV.smul hF (hF.inv _ (CV.dot hF r1 (gr a)) fun y => ((ps y).a1 a).ne') (gr a))
  have Ur : ∀ i, CV F fun y => U y i := fun i => by fin_cases i <;> exact gr _
  let h : S → EV 4 := fun y i => l1 y ⬝ᵥ U y i
  have hh : CV F h := fun i => CV.dot hF r1 (Ur i)
  have z0 : ∀ y v, co (p y) (U y) (g y v) 0 = 0 := fun y v => (co_0 (hB y) (p2 y) (U2 y) _).trans ((ps y).a2 v)
  have v1 : ∀ y z, l1 y ⬝ᵥ z = h y ⬝ᵥ tl (p y) (U y) z - co (p y) (U y) z 0 := fun y z => co_1 (hB y) (p1 y) z
  have z1 : ∀ y v, co (p y) (U y) (g' y v) 0 = h y ⬝ᵥ tl (p y) (U y) (g' y v) := fun y v => by
    have := v1 y (g' y v); rw [(ps y).b1] at this; linarith
  have w1 : ∀ y v, h y ⬝ᵥ tl (p y) (U y) (g y v) = l1 y ⬝ᵥ g y v := fun y v => by rw [v1, z0, sub_zero]
  have w2 : ∀ y v, h y ⬝ᵥ tl (p y) (U y) (g' y v) = l2 y ⬝ᵥ g' y v := fun y v => by rw [← z1]; exact co_0 (hB y) (p2 y) (U2 y) _
  obtain ⟨l, Q⟩ := co_fam hF pr Ur hB gr (τ := fun _ => 0) (fun y v => by rw [zero_dotProduct]; exact z0 y v) H
  obtain ⟨l', Q'⟩ := co_fam hF pr Ur hB gr' (τ := h) z1 H'
  refine ⟨p, U, h, hB, z0, z1, slab_frame hF hh Q (fun y v => ?_) Q' (fun y v => ?_) C C' hM ?_⟩
  · exact ((ps y).a1 v).trans_eq (w1 y v).symm
  · exact ((ps y).b2 v).trans_eq (w2 y v).symm
  · have n1 : ∀ y v, nrm (h y) (Fin.tail (co (p y) (U y) (g y v))) = tl (p y) (U y) (nr (l1 y) (g y) v) := fun y v => by
      unfold nr; rw [map_smul, ← w1]; rfl
    have n2 : ∀ y v, nrm (h y) (Fin.tail (co (p y) (U y) (g' y v))) = tl (p y) (U y) (nr (l2 y) (g' y) v) := fun y v => by
      unfold nr; rw [map_smul, ← w2]; rfl
    have f1 : ∀ y i, cfr h (fun y v => Fin.tail (co (p y) (U y) (g y v))) a b c d y i = tl (p y) (U y) (frm (l1 y) (g y) a b c d i) := fun y i => by
      fin_cases i <;> simp only [cfr, frm, n1] <;> exact (map_sub _ _ _).symm
    have f2 : ∀ y i, cfr h (fun y v => Fin.tail (co (p y) (U y) (g' y v))) a' b' c' d' y i = tl (p y) (U y) (frm (l2 y) (g' y) a' b' c' d' i) := fun y i => by
      fin_cases i <;> simp only [cfr, frm, n2] <;> exact (map_sub _ _ _).symm
    funext y j
    refine (f2 y j).trans ?_
    rw [e, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, ← f1]

end PT4.Jl
