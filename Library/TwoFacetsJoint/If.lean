/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.NullToSteps
public import Library.TwoFacetsJoint.PairFamily
public import Library.TwoPolygonsJointAll.Models

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`facetIfS : FacetIfS`: S a non-empty basic set over Q, not only compact or closed; g, g' regular families of cones over 3-polytopes with constant face lists; if the joint frame map is null-homotopic in GL_3(R), semialgebraically (`NullFrG`), then the family is realized.

The half "if" of theorem 1 for two marked facets, every S.
(1) Take a closed model θ : S1 -> S and pull everything back. (2) Take explicit forms l1', l2' (`form_ex`). The conditions on the forms are convex, so (1-t) l + t l' are forms for all (t, y). The frame map of the family over [0,1] x S1 with these forms joins M to the explicit frame map M0, because the frame map is determined by the forms and corners (the corner frame is linearly independent). So M0 is null-homotopic. (3) M0 is a finite product of explicit steps. So `facetPair` applies over S1. (4) A realization over S1 is one over S by composition with θ. For compact S: S is closed, the Gram-Schmidt part of M0 is a null-homotopic map into SO(3), so `nullS_compact` applies.

Notes on the statements. `RealizedF` is that: one type, class space S by a model, every realization has the joint class of its point. No cited theorem.

=== STATEMENTS
* facetIfS, facetIfC, forms_change : The half "if" of theorem 1 for two marked facets, every S. `facetIfS : FacetIfS`: S a non-empty basic set over Q, not only compact or closed; g, g' regular families of cones over 3-polytopes with constant face lists; if the joint frame map is null-homotopic in GL_3(R), semialgebraically (`NullFrG`), then the family is realized.
* frm_li : The frame of a corner is linearly independent
* frm_uniq : The frame map is determined by the forms and the corners
* pos_seg : The conditions on the forms are convex
* cdt_cat : Concatenation of two functions on [0,1] x S
* cat : a homotopy from M to N in GL_3(R) carries `NullG` from M to N
* stepFr_of : The steps from the condition, S closed
* realizedF_model : a realization over a model of S is a realization over S
-/

/-! # Two facets joint: if

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jf

open PT4.Jc

open PT4.Dm PT4.Fp PT4.Jl unitInterval

section one

variable {V V' : Type} [Fintype V] [Fintype V'] {L : Set (Set V)} {L' : Set (Set V')} {g : V → EV 5} {g' : V' → EV 5} {l1 l2 : EV 5}

/-- the frame of a corner is linearly independent -/
theorem frm_li (K : Fac3 L g) (P : Pos2 g g' l1 l2) {a b c d : V} {A B : Ft L} (C : Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B) (v1 : V') {v : Fin 3 → ℝ} (z : ∑ j, v j • frm l1 g a b c d j = 0) : v = 0 := by
  let p : EV 5 := nr l2 g' v1 - nr l1 g a
  have p1 : l1 ⬝ᵥ p = -1 := by
    simp only [p, nr]; rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, P.b1, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ (P.a1 a).ne', mul_zero, zero_sub]
  have p2 : l2 ⬝ᵥ p = 1 := by
    simp only [p, nr]; rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, P.a2, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ (P.b2 v1).ne', mul_zero, sub_zero]
  have li := crn_li K P.a1 P.a2 p1 p2 C
  have li := Fintype.linearIndependent_iff.1 li ![-((v 0 + v 1 + v 2) * (l1 ⬝ᵥ g a)⁻¹), v 0 * (l1 ⬝ᵥ g b)⁻¹, v 1 * (l1 ⬝ᵥ g c)⁻¹, v 2 * (l1 ⬝ᵥ g d)⁻¹] (by
    rw [Fin.sum_univ_four]
    rw [Fin.sum_univ_three] at z
    have z : v 0 • (nr l1 g b - nr l1 g a) + v 1 • (nr l1 g c - nr l1 g a) + v 2 • (nr l1 g d - nr l1 g a) = 0 := z
    unfold nr at z
    show (-((v 0 + v 1 + v 2) * (l1 ⬝ᵥ g a)⁻¹)) • g a + (v 0 * (l1 ⬝ᵥ g b)⁻¹) • g b + (v 1 * (l1 ⬝ᵥ g c)⁻¹) • g c + (v 2 * (l1 ⬝ᵥ g d)⁻¹) • g d = 0
    rw [← z]; module)
  funext j
  fin_cases j
  · exact (mul_eq_zero.1 (li 1)).resolve_right (inv_ne_zero (P.a1 _).ne')
  · exact (mul_eq_zero.1 (li 2)).resolve_right (inv_ne_zero (P.a1 _).ne')
  · exact (mul_eq_zero.1 (li 3)).resolve_right (inv_ne_zero (P.a1 _).ne')

/-- the frame map is determined by the forms and the corners -/
theorem frm_uniq (K : Fac3 L g) (P : Pos2 g g' l1 l2) {a b c d : V} {A B : Ft L} (C : Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B) (v1 : V') {w : Fin 3 → EV 5} {M N : M3} (hM : ∀ j, w j = ∑ i, M i j • frm l1 g a b c d i) (hN : ∀ j, w j = ∑ i, N i j • frm l1 g a b c d i) : M = N := by
  ext i j
  have := frm_li K P C v1 (v := fun i => M i j - N i j) (by simp only [sub_smul, Finset.sum_sub_distrib]; rw [← hM j, ← hN j, sub_self])
  exact sub_eq_zero.1 (congrFun this i)

/-- the conditions on the forms are convex -/
theorem pos_seg {m1 m2 : EV 5} (P : Pos2 g g' l1 l2) (Q : Pos2 g g' m1 m2) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : Pos2 g g' ((1 - t) • l1 + t • m1) ((1 - t) • l2 + t • m2) := by
  have ps : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < (1 - t) * x + t * y := fun {x y} hx hy => by
    rcases t0.eq_or_lt with h | h
    · rw [← h]; simpa using hx
    · have := mul_pos h hy; have := mul_nonneg (sub_nonneg.2 t1) hx.le; linarith
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_⟩ <;> rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  · exact ps (P.a1 v) (Q.a1 v)
  · rw [P.a2, Q.a2]; ring
  · rw [P.b1, Q.b1]; ring
  · exact ps (P.b2 v) (Q.b2 v)

end one

section fam

variable {S : Type} {V V' : Type} [Fintype V] [Fintype V'] {L : Set (Set V)} {L' : Set (Set V')} {g : S → V → EV 5} {g' : S → V' → EV 5}

/-- two choices of the forms, the same corners: the frame maps are joined in GL_3(R), in the class -/
theorem forms_change {G : Set (I × S → ℝ)} (hG : FunCls G) (gt : (fun x : I × S => (x.1 : ℝ)) ∈ G) (gr : ∀ v a, (fun x : I × S => g x.2 v a) ∈ G) (gr' : ∀ v a, (fun x : I × S => g' x.2 v a) ∈ G) (K : ∀ y, Fac3 L (g y)) (K' : ∀ y, Fac3 L' (g' y))
    {l1 l2 m1 m2 : S → EV 5} (r1 : ∀ a, (fun x : I × S => l1 x.2 a) ∈ G) (r2 : ∀ a, (fun x : I × S => l2 x.2 a) ∈ G) (r3 : ∀ a, (fun x : I × S => m1 x.2 a) ∈ G) (r4 : ∀ a, (fun x : I × S => m2 x.2 a) ∈ G)
    (ps : ∀ y, Pos2 (g y) (g' y) (l1 y) (l2 y)) (qs : ∀ y, Pos2 (g y) (g' y) (m1 y) (m2 y))
    {a b c d : V} {A B : Ft L} {a' b' c' d' : V'} {A' B' : Ft L'} (C : Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B) (C' : Cor (fun (f : Ft L') v => v ∈ f.1) a' b' c' d' A' B')
    {M N : S → M3} (hM : ∀ y j, frm (l2 y) (g' y) a' b' c' d' j = ∑ i, M y i j • frm (l1 y) (g y) a b c d i) (hN : ∀ y j, frm (m2 y) (g' y) a' b' c' d' j = ∑ i, N y i j • frm (m1 y) (g y) a b c d i) :
    ∃ Q : I × S → M3, (∀ i j, (fun x => Q x i j) ∈ G) ∧ (∀ x, (Q x).det ≠ 0) ∧ (∀ y, Q (0, y) = M y) ∧ ∀ y, Q (1, y) = N y := by
  have sg : ∀ {u w : S → EV 5}, (∀ a, (fun x : I × S => u x.2 a) ∈ G) → (∀ a, (fun x : I × S => w x.2 a) ∈ G) → CV G fun x : I × S => (1 - x.1.1) • u x.2 + x.1.1 • w x.2 := fun {u w} hu hw a =>
    hG.add _ (hG.mul _ (cls_sub hG (cls_one hG) gt) _ (hu a)) _ (hG.mul _ gt _ (hw a))
  have px : ∀ x : I × S, Pos2 (g x.2) (g' x.2) ((1 - x.1.1) • l1 x.2 + x.1.1 • m1 x.2) ((1 - x.1.1) • l2 x.2 + x.1.1 • m2 x.2) := fun x => pos_seg (ps x.2) (qs x.2) x.1.2.1 x.1.2.2
  obtain ⟨Q, q1, q2, q3⟩ := frm_rel (S := I × S) hG (g := fun x => g x.2) (g' := fun x => g' x.2) gr gr' (fun x => K x.2) (fun x => K' x.2) (sg r1 r3) (sg r2 r4) px C C'
  refine ⟨Q, q1, q2, fun y => frm_uniq (K y) (ps y) C a' (fun j => ?_) (hM y), fun y => frm_uniq (K y) (qs y) C a' (fun j => ?_) (hN y)⟩
  · have := q3 (0, y) j
    simpa only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero] using this
  · have := q3 (1, y) j
    simpa only [Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add] using this

/-- explicit forms in a class -/
theorem forms_ex [Nonempty S] {F : Set (S → ℝ)} (hF : FunCls F) (gr : ∀ v, CV F fun y => g y v) (gr' : ∀ v, CV F fun y => g' y v) (K : ∀ y, Fac3 L (g y)) (K' : ∀ y, Fac3 L' (g' y)) (P : ∀ y, ∃ l1 l2, Pos2 (g y) (g' y) l1 l2) :
    ∃ l1 l2 : S → EV 5, CV F l1 ∧ CV F l2 ∧ ∀ y, Pos2 (g y) (g' y) (l1 y) (l2 y) := by
  obtain ⟨v0⟩ := fac_ne' (K (Classical.arbitrary S))
  obtain ⟨v1⟩ := fac_ne' (K' (Classical.arbitrary S))
  obtain ⟨l2, r2, h2⟩ := form_ex hF gr gr' K K' P v1
  obtain ⟨l1, r1, h1⟩ := form_ex hF gr' gr K' K (fun y => by obtain ⟨l1, l2, P⟩ := P y; exact ⟨l2, l1, P.symm⟩) v0
  exact ⟨l1, l2, r1, r2, fun y => ⟨(h1 y).2, (h2 y).1, (h1 y).1, (h2 y).2⟩⟩

end fam

/-! ## Homotopies in the class CDT -/
def tA (t : I) : I := ⟨min (2 * t.1) 1, le_min (by have := t.2.1; linarith) zero_le_one, min_le_right _ _⟩

def tB (t : I) : I := ⟨max (2 * t.1 - 1) 0, le_max_right _ _, max_le (by have := t.2.2; linarith) zero_le_one⟩

/-- concatenation of two functions on [0,1] x S -/
theorem cdt_cat {k : Type} [Finite k] {S : Set (k → ℝ)} {f f' : I × S → ℝ} (h : f ∈ CDT S) (h' : f' ∈ CDT S) (e : ∀ y, f (1, y) = f' (0, y)) :
    (fun x : I × S => if x.1.1 ≤ 1 / 2 then f (tA x.1, x.2) else f' (tB x.1, x.2)) ∈ CDT S := by
  classical
  obtain ⟨ch, f1, a1, a2⟩ := h
  obtain ⟨ch', f2, b1, b2⟩ := h'
  have c1 : Continuous tA := by unfold tA; fun_prop
  have c2 : Continuous tB := by unfold tB; fun_prop
  refine ⟨?_, ?_⟩
  · refine Continuous.if_le (ch.comp ((c1.comp continuous_fst).prodMk continuous_snd)) (ch'.comp ((c2.comp continuous_fst).prodMk continuous_snd)) (continuous_subtype_val.comp continuous_fst) continuous_const fun x hx => ?_
    have e1 : tA x.1 = 1 := Subtype.ext (by show min (2 * x.1.1) 1 = 1; rw [hx]; norm_num)
    have e2 : tB x.1 = 0 := Subtype.ext (by show max (2 * x.1.1 - 1) 0 = 0; rw [hx]; norm_num)
    show f (tA x.1, x.2) = f' (tB x.1, x.2)
    rw [e1, e2, e]
  have cmp : ∀ {f : (k ⊕ Unit → ℝ) → ℝ} {r : (k ⊕ Unit → ℝ) → ℝ}, DF f → DF r → DF fun z => f (Sum.elim (fun i => z (.inl i)) fun _ => r z) := fun {f r} hf hr => by
    have := hf.comp (f := Sum.elim (fun i (z : k ⊕ Unit → ℝ) => z (.inl i)) fun _ => r) (by rintro (i | i); exacts [DF.crd _, hr])
    have e : (fun z : k ⊕ Unit → ℝ => f (Sum.elim (fun i => z (.inl i)) fun _ => r z)) = fun z => f fun i => (Sum.elim (fun i (z : k ⊕ Unit → ℝ) => z (.inl i)) fun _ => r : k ⊕ Unit → (k ⊕ Unit → ℝ) → ℝ) i z := by
      funext z; congr 1; funext i; rcases i with i | i <;> rfl
    rw [e]; exact this
  have t : DF fun z : k ⊕ Unit → ℝ => z (.inr ()) := DF.crd _
  have m1 := cmp a1 (((DF.rat 2).mul t).min (DF.rat 1))
  have m2 := cmp b1 ((((DF.rat 2).mul t).sub (DF.rat 1)).max (DF.rat 0))
  refine ⟨_, DF.ite (Dn.le t (DF.rat (1 / 2))) m1 m2, fun x => ?_⟩
  have half : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
  simp only [Sum.elim_inl, Sum.elim_inr, half, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
  split_ifs
  · exact a2 (tA x.1, x.2)
  · exact b2 (tB x.1, x.2)

/-- a homotopy from M to N in GL_3(R) carries `NullG` from M to N -/
theorem NullG.cat {k : Type} [Finite k] {S : Set (k → ℝ)} {M N : S → M3} (h : NullG (CDT S) M) {Q : I × S → M3} (q1 : ∀ i j, (fun x => Q x i j) ∈ CDT S) (q2 : ∀ x, (Q x).det ≠ 0) (q3 : ∀ y, Q (0, y) = M y) (q4 : ∀ y, Q (1, y) = N y) : NullG (CDT S) N := by
  obtain ⟨K, H, h1, h2, h3, h4⟩ := h
  refine ⟨K, fun x => if x.1.1 ≤ 1 / 2 then H (tA x.1, x.2) else Q (tB x.1, x.2), fun i j => ?_, fun x => ?_, fun y => ?_, fun y => ?_⟩
  · have := cdt_cat (h1 i j) (q1 i j) fun y => by simp only [h4, q3]
    convert this using 1
    funext x; show (if _ then _ else _ : M3) i j = _; split_ifs <;> rfl
  · show (if _ then _ else _ : M3).det ≠ 0
    split_ifs; exacts [h2 _, q2 _]
  · show (if (0 : ℝ) ≤ 1 / 2 then H (tA 0, y) else _) = K
    rw [ite_eq_left (by norm_num), show tA 0 = 0 from Subtype.ext (by simp [tA])]; exact h3 y
  · show (if (1 : ℝ) ≤ 1 / 2 then _ else Q (tB 1, y)) = N y
    rw [ite_eq_right (by norm_num), show tB 1 = 1 from Subtype.ext (by show max (2 * (1 : ℝ) - 1) 0 = 1; norm_num)]; exact q4 y

variable {s s' : Type} {E H : Finset (MvPolynomial s ℚ)} {E' H' : Finset (MvPolynomial s' ℚ)}

/-- composition with a regular map -/
theorem cdt_pull [Finite s] {θ : Basic E' H' → Basic E H} (cθ : Continuous θ) (hθ : ∀ i, Reg E' H' fun y => (θ y).1 i) {f : I × Basic E H → ℝ} (h : f ∈ CDT (Basic E H)) : (fun x : I × Basic E' H' => f (x.1, θ x.2)) ∈ CDT (Basic E' H') := by
  obtain ⟨c, a, a1, a2⟩ := h
  choose t t1 t2 using fun i => expl_df (.reg (hθ i))
  refine ⟨c.comp (continuous_fst.prodMk (cθ.comp continuous_snd)), _, a1.comp (f := Sum.elim (fun i z => t i fun j => z (.inl j)) fun _ z => z (.inr ())) (by rintro (i | i); exacts [(t1 i).sub' Sum.inl, DF.crd _]), fun x => ?_⟩
  refine Eq.trans (congrArg a (funext fun i => ?_)) (a2 (x.1, θ x.2))
  rcases i with i | i; exacts [t2 i x.2, rfl]

variable {V V' : Type} {L : Set (Set V)} {L' : Set (Set V')}

theorem nfr_pull [Finite s] {θ : Basic E' H' → Basic E H} (cθ : Continuous θ) (hθ : ∀ i, Reg E' H' fun y => (θ y).1 i) {g : Basic E H → V → EV 5} {g' : Basic E H → V' → EV 5} (N : NFr (CD (Basic E H)) (CDT (Basic E H)) L L' g g') :
    NFr (CD (Basic E' H')) (CDT (Basic E' H')) L L' (fun y => g (θ y)) fun y => g' (θ y) := by
  obtain ⟨l1, l2, a, b, c, d, A, B, a', b', c', d', A', B', M, h1, h2, h3, h4, h5, h6, K, Ho, k1, k2, k3, k4⟩ := N
  exact ⟨fun y => l1 (θ y), fun y => l2 (θ y), a, b, c, d, A, B, a', b', c', d', A', B', fun y => M (θ y), fun i => cd_pull cθ hθ (h1 i), fun i => cd_pull cθ hθ (h2 i), fun y => h3 _, h4, h5, fun y => h6 _,
    K, fun x => Ho (x.1, θ x.2), fun i j => cdt_pull cθ hθ (k1 i j), fun x => k2 _, fun y => k3 _, fun y => k4 _⟩

theorem cdt_tm {k : Type} (S : Set (k → ℝ)) : (fun x : I × S => (x.1 : ℝ)) ∈ CDT S := ⟨continuous_subtype_val.comp continuous_fst, _, DF.crd (.inr ()), fun _ => rfl⟩

/-- the steps from the condition, S closed -/
theorem stepFr_of [Fintype s] [ne : Nonempty (Basic E H)] (cl : IsClosed (Basic E H)) [Fintype V] [Fintype V'] {g : Basic E H → V → EV 5} {g' : Basic E H → V' → EV 5} (gr : ∀ v a, Expl E H fun y => g y v a) (gr' : ∀ v a, Expl E H fun y => g' y v a)
    (K : ∀ y, Fac3 L (g y)) (K' : ∀ y, Fac3 L' (g' y)) (N : NFr (CD (Basic E H)) (CDT (Basic E H)) L L' g g') : StepFr {f | Expl E H f} L L' g g' := by
  have hF := PT4.Jl.expl_cls E H
  obtain ⟨l1, l2, a, b, c, d, A, B, a', b', c', d', A', B', M, h1, h2, h3, h4, h5, h6, NM⟩ := N
  obtain ⟨m1, m2, r1, r2, ps⟩ := forms_ex hF gr gr' K K' fun y => ⟨_, _, h3 y⟩
  obtain ⟨M0, u1, u2, u3⟩ := frm_rel hF gr gr' K K' r1 r2 ps h4 h5
  have up : ∀ {f : Basic E H → ℝ}, Expl E H f → (fun x : I × Basic E H => f x.2) ∈ CDT (Basic E H) := fun h => cdt_snd (expl_cd h)
  obtain ⟨Q, q1, q2, q3, q4⟩ := forms_change (cdt_cls _) (cdt_tm _) (fun v a => up (gr v a)) (fun v a => up (gr' v a)) K K' (fun a => cdt_snd (h1 a)) (fun a => cdt_snd (h2 a)) (fun a => up (r1 a)) (fun a => up (r2 a)) h3 ps h4 h5 h6 u3
  exact ⟨m1, m2, a, b, c, d, A, B, a', b', c', d', A', B', M0, r1, r2, ps, h4, h5, eprod_null cl u1 u2 (NM.cat q1 q2 q3 q4), u3⟩

/-- a realization over a model of S is a realization over S -/
theorem realizedF_model (θ : Basic E' H' ≃ₜ Basic E H) (hθ : IsModel E H E' H' θ) [Finite s] {g : Basic E H → V → EV 5} {g' : Basic E H → V' → EV 5} (R : RealizedF E' H' L L' (fun y => g (θ y)) fun y => g' (θ y)) : RealizedF E H L L' g g' := by
  obtain ⟨U, fU, Q, e, e', s2, f2, E2, H2, θ2, m2, q1, q2, q3, i1, i2, i3, q4, q5, q6, q7⟩ := R
  refine ⟨U, fU, fun y => Q (θ.symm y), e, e', s2, f2, E2, H2, θ2.trans θ, fun i => ?_, fun u k => ?_, fun y => q2 _, fun y y' => q3 _ _, i1, i2, i3, fun y => q4 _, fun y => q5 _, fun y => q6 _, fun y0 => ?_⟩
  · exact Reg.pullM m2 (hθ i)
  · simpa using q1 u k
  · obtain ⟨Θ, ⟨Θ', b, rfl⟩, t1, t2⟩ := q7 (θ.symm y0)
    refine ⟨(Θ'.trans θ2).trans θ, ⟨Θ', b, rfl⟩, fun w y => ?_, fun w => t2 w⟩
    rw [← t1 w (θ.symm y)]
    exact θ.toEquiv.eq_symm_apply.symm

/-- THE HALF "IF" OF THEOREM 1, EVERY S -/
theorem facetIfS : FacetIfS := by
  intro s _ E H hne V V' _ _ L L' g g' gr gr' K K' N
  obtain ⟨s1, _, E1, H1, θ1, cl1, mo1, -⟩ := PT4.Jm.modelEx s E H 0 (fun i => i.elim0) fun i => i.elim0
  have : Nonempty (Basic E1 H1) := ⟨θ1.symm ⟨_, hne.some_mem⟩⟩
  have gr1 : ∀ v a, Reg E1 H1 fun y => g (θ1 y) v a := fun i a => Reg.pullM mo1 (gr i a)
  have gr2 : ∀ v a, Reg E1 H1 fun y => g' (θ1 y) v a := fun i a => Reg.pullM mo1 (gr' i a)
  unfold NullFrG at N
  rw [csF_eq (basic_dn E H), csG_eq (basic_dn E H)] at N
  exact realizedF_model θ1 mo1 (facetPair s1 E1 H1 ⟨_, (Classical.arbitrary (Basic E1 H1)).2⟩ V V' L L' _ _ gr1 gr2 (fun y => K _) (fun y => K' _)
    (stepFr_of cl1 (fun v a => .reg (gr1 v a)) (fun v a => .reg (gr2 v a)) (fun y => K _) (fun y => K' _) (nfr_pull θ1.continuous mo1 N)))

/-- THE HALF "IF" FOR A COMPACT S, with a continuous null-homotopy -/
def FacetIfC : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → IsCompact (Basic E H) →
  ∀ (V V' : Type) [Fintype V] [Fintype V'] (L : Set (Set V)) (L' : Set (Set V')) (g : Basic E H → V → EV 5) (g' : Basic E H → V' → EV 5),
  (∀ v a, Reg E H fun y => g y v a) → (∀ v a, Reg E H fun y => g' y v a) → (∀ y, Fac3 L (g y)) → (∀ y, Fac3 L' (g' y)) → NullFrN L L' g g' → RealizedF E H L L' g g'

theorem facetIfC : FacetIfC := by
  intro s _ E H hne hc V V' _ _ L L' g g' gr gr' K K' N
  have : Nonempty (Basic E H) := hne.to_subtype
  have hF := PT4.Jl.expl_cls E H
  obtain ⟨l1, l2, a, b, c, d, A, B, a', b', c', d', A', B', M, h1, h2, h3, h4, h5, h6, Kc, Ho, k1, k2, k3, k4⟩ := N
  have eg : ∀ v, CV {f | Expl E H f} fun y => g y v := fun v a => .reg (gr v a)
  have eg' : ∀ v, CV {f | Expl E H f} fun y => g' y v := fun v a => .reg (gr' v a)
  obtain ⟨m1, m2, r1, r2, ps⟩ := forms_ex hF eg eg' K K' fun y => ⟨_, _, h3 y⟩
  obtain ⟨M0, u1, u2, u3⟩ := frm_rel hF eg eg' K K' r1 r2 ps h4 h5
  have up : ∀ {f : Basic E H → ℝ}, Expl E H f → Continuous fun x : I × Basic E H => f x.2 := fun h => (expl_cont h).comp continuous_snd
  obtain ⟨Q, q1, q2, q3, q4⟩ := forms_change (PT4.Jl.cont_cls _) (continuous_subtype_val.comp continuous_fst) (fun v a => up (eg v a)) (fun v a => up (eg' v a)) K K' (fun a => Continuous.comp (h1 a) continuous_snd) (fun a => Continuous.comp (h2 a) continuous_snd) (fun a => up (r1 a)) (fun a => up (r2 a)) h3 ps h4 h5 h6 u3
  have k0 : Kc.det ≠ 0 := by rw [← k3 (Classical.arbitrary _)]; exact k2 _
  have s1 := null_sign (fun f hf => hf) k1 k2 k3 k4
  have s2 : ∀ y, 0 < (M y).det * (M0 y).det := fun y => by
    have := null_sign (S := Unit) (G := {f : I × Unit → ℝ | Continuous f}) (fun f hf => hf) (M := fun _ => M0 y) (K := M y) (H := fun x => Q (x.1, y)) (fun i j => Continuous.comp (q1 i j) (continuous_fst.prodMk continuous_const)) (fun _ => q2 _) (fun _ => q3 y) (fun _ => q4 y) ()
    exact this
  have s3 : ∀ y, 0 < Kc.det * (M0 y).det := fun y => by
    have := mul_pos (s1 y) (s2 y)
    by_contra q; push Not at q
    nlinarith [mul_nonneg (mul_self_nonneg (M y).det) (neg_nonneg.2 q)]
  refine facetPair s E H hne V V' L L' g g' gr gr' K K' ⟨m1, m2, a, b, c, d, A, B, a', b', c', d', A', B', M0, r1, r2, ps, h4, h5, eprod_ns hc.isClosed u1 u2 k0 s3 fun R hR => ?_, u3⟩
  refine nullS_compact hc R (fun i j => by simp only [hR]; exact c_rg hF u1 u2 i j) ?_
  have e1 := c_rg (PT4.Jl.cont_cls _) k1 k2
  have e2 := c_rg (PT4.Jl.cont_cls _) q1 q2
  let R0 : C(Basic E H, SO3) := ⟨fun y => ⟨Rg (M y), Jo.gs_mem (cr_q (by rw [← k4]; exact k2 _))⟩, ent_cont fun i j => by
    have := Continuous.comp (e1 i j) (continuous_const.prodMk continuous_id : Continuous fun y : Basic E H => ((1 : I), y))
    show Continuous fun y => Rg (M y) i j
    simpa only [Function.comp_def, k4, id] using this⟩
  have f1 : (ContinuousMap.const (Basic E H) (⟨Rg Kc, Jo.gs_mem (cr_q k0)⟩ : SO3)).Homotopic R0 :=
    ⟨⟨⟨fun x => ⟨Rg (Ho x), Jo.gs_mem (cr_q (k2 x))⟩, ent_cont e1⟩, fun y => Subtype.ext (congrArg Rg (k3 y)), fun y => Subtype.ext (congrArg Rg (k4 y))⟩⟩
  have f2 : R0.Homotopic R :=
    ⟨⟨⟨fun x => ⟨Rg (Q x), Jo.gs_mem (cr_q (q2 x))⟩, ent_cont e2⟩, fun y => Subtype.ext (congrArg Rg (q3 y)), fun y => Subtype.ext ((congrArg Rg (q4 y)).trans (hR y).symm)⟩⟩
  exact ⟨_, (f1.trans f2).symm⟩

end PT4.Jf
